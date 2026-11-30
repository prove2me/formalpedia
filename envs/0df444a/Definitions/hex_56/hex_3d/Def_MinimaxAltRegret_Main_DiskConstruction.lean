-- Prove2me | Definitions.hex_56.hex_3d.Def_MinimaxAltRegret_Main_DiskConstruction
-- name    : MinimaxAltRegret_Main_DiskConstruction
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T15:18:00.501212+00:00
-- url     : https://prove2.me/theorems/563d938d-2352-5c63-9a00-9fa2c89f7698
-- title:
--   The multiscale disk environment of Lemma B.1
-- statement:
--   The multiscale random environment on the unit disk $D=\{x\in\mathbb R^2:\|x\|_2\le1\}$ used in the proof of Lemma B.1.
--
--   1. **Losses.** For a boundary point $w=(\cos\varphi,\sin\varphi)$ (`diskDir φ`) and $\delta>0$,
--   $$H^{(1)}_w(x)=\frac{1-\langle w,x\rangle}{2},\qquad H^{(2)}_{w,\delta}(x)=\frac12\max\Bigl\{1-\frac{1-\langle w,x\rangle}{\delta},0\Bigr\}\quad\text{(Eqs. (27)-(28))}.$$
--   2. **Scales (Eq. (29)).** $r=1/4096$, $\delta_j=r^{j}/8$, $p_j=\delta_j/(1+\delta_j)$, $n_j=\lfloor1/(2p_j)\rfloor$, $\alpha_j=\arccos(1-\delta_j)$, for zero-based epochs $j=0,1,\dots$.
--   3. **Epochs.** Epoch $j$ starts at round $\tau_j=\sum_{k<j}(n_k+1)$, has $n_j$ active rounds and one zero-loss separator; `diskEpochOf t` is the epoch containing round $t$, and `diskEpochs T` is the largest $J$ with $\tau_J\le T$.
--   4. **Randomness (Eqs. (30)-(31)).** Given Bernoulli outcomes $\beta_t$, epoch $j$ is a hit if some active round has $\beta_t=1$; the reference angle after $j$ epochs is $\varphi_j=\sum_{k<j}\alpha_k\mathbf 1\{\text{epoch }k\text{ is a hit}\}$. Active round $t$ of epoch $j<J$ carries $H^{(2)}_{w_j,\delta_j}$ if $\beta_t=1$ and $H^{(1)}_{w_j}$ otherwise, with $w_j=(\cos\varphi_j,\sin\varphi_j)$; all other rounds carry the zero loss. Each active bit is Bernoulli$(p_j)$, and outcome vectors $b\in\{0,1\}^T$ get the product weight `diskWeight J T b`.
--   5. **Epoch quantities.** $L_j=\sum_{t\in I_j}(f_t(x_t)+f_t(x_{t+1}))$ (`diskEpochPlay`) and $C_j(v)=2\sum_{t\in I_j}f_t(v)$ (`diskEpochCost`).
--
--   These objects are fixed before play, so the environment is oblivious; they are shared by all the lemmas that decompose the proof of Lemma B.1.
-- source:
--   Mengxiao Zhang, Minimax Alternating Regret for the Experts Problem and Online Convex Optimization, STOC 2027 submission #57 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/57.pdf, printed pp. 16-18 (PDF pp. 17-19), proof of Lemma B.1, Eqs. (27)-(31)

import Mathlib
import Definitions.hex_ba.hex_eb.Def_MinimaxAltRegret_Main_LowerConstruction

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace MinimaxAltRegret.Main

/-- The boundary point `(cos φ, sin φ)` of the unit disk. -/
def diskDir (φ : ℝ) : Point 2 := !₂[Real.cos φ, Real.sin φ]

/-- Eq. (27): `H^(1)_w(x) = (1 - ⟨w,x⟩)/2` with `w = diskDir φ`. -/
def diskH1 (φ : ℝ) (x : Point 2) : ℝ := (1 - inner ℝ (diskDir φ) x) / 2

/-- Eq. (28): `H^(2)_{w,δ}(x) = (1/2) max {1 - (1 - ⟨w,x⟩)/δ, 0}` with `w = diskDir φ`. -/
def diskH2 (φ δ : ℝ) (x : Point 2) : ℝ :=
  (1 / 2) * max (1 - (1 - inner ℝ (diskDir φ) x) / δ) 0

/-- Eq. (29), zero-based epochs: `r = 1/4096`, `δ_j = r^j/8`, `p_j = δ_j/(1+δ_j)`,
`n_j = ⌊1/(2p_j)⌋`, `α_j = arccos(1-δ_j)`. -/
def diskScale : ℝ := 1 / 4096
def diskDelta (j : ℕ) : ℝ := (1 / 8) * diskScale ^ j
def diskProb (j : ℕ) : ℝ := diskDelta j / (1 + diskDelta j)
def diskLen (j : ℕ) : ℕ := ⌊1 / (2 * diskProb j)⌋₊
def diskAngle (j : ℕ) : ℝ := Real.arccos (1 - diskDelta j)

/-- Zero-based first round `τ_j` of epoch `j`; epoch `j` has `diskLen j` active rounds
followed by one zero-loss separator round. -/
def diskStart (j : ℕ) : ℕ := ∑ k ∈ Finset.range j, (diskLen k + 1)

/-- The epoch containing round `t`. -/
def diskEpochOf (t : ℕ) : ℕ := Nat.findGreatest (fun k => diskStart k ≤ t) t

/-- The number `J` of complete epochs fitting in horizon `T`. -/
def diskEpochs (T : ℕ) : ℕ := Nat.findGreatest (fun J => diskStart J ≤ T) T

/-- `N_j ≥ 1`: some active round of epoch `j` carries an `H^(2)` loss (bit `true`). -/
abbrev diskHit (β : ℕ → Bool) (j : ℕ) : Prop :=
  ∃ i ∈ Finset.range (diskLen j), β (diskStart j + i) = true

/-- Eq. (31): the angle of `w_{j}` (zero-based), rotated by `α_k` after every hit epoch. -/
def diskPhase (β : ℕ → Bool) (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range j, (if diskHit β k then diskAngle k else 0)

/-- Eq. (30): loss of round `t` with `J` epochs and Bernoulli outcomes `β`. -/
def diskLoss (J : ℕ) (β : ℕ → Bool) (t : ℕ) : Point 2 → ℝ :=
  if diskEpochOf t < J ∧ t < diskStart (diskEpochOf t) + diskLen (diskEpochOf t) then
    (if β t then diskH2 (diskPhase β (diskEpochOf t)) (diskDelta (diskEpochOf t))
      else diskH1 (diskPhase β (diskEpochOf t)))
  else 0

/-- Success probability of the Bernoulli variable of round `t` (zero when inactive). -/
def diskBitProb (J t : ℕ) : ℝ :=
  if diskEpochOf t < J ∧ t < diskStart (diskEpochOf t) + diskLen (diskEpochOf t) then
    diskProb (diskEpochOf t) else 0

/-- Product Bernoulli weight of an outcome vector. -/
def diskWeight (J T : ℕ) (b : Fin T → Bool) : ℝ :=
  ∏ t : Fin T, (if b t then diskBitProb J t else 1 - diskBitProb J t)

/-- Extension of an outcome vector by `false`. -/
def diskBits (T : ℕ) (b : Fin T → Bool) : ℕ → Bool :=
  fun t => if h : t < T then b ⟨t, h⟩ else false

/-- `L_j`: the learner's paired loss on epoch `j`. -/
def diskEpochPlay (J : ℕ) (β : ℕ → Bool) (j : ℕ) (x : ℕ → Point 2) : ℝ :=
  ∑ i ∈ Finset.range (diskLen j),
    (diskLoss J β (diskStart j + i) (x (diskStart j + i)) +
      diskLoss J β (diskStart j + i) (x (diskStart j + i + 1)))

/-- `C_j(v)`: the doubled comparator loss of `v` on epoch `j`. -/
def diskEpochCost (J : ℕ) (β : ℕ → Bool) (j : ℕ) (v : Point 2) : ℝ :=
  2 * ∑ i ∈ Finset.range (diskLen j), diskLoss J β (diskStart j + i) v

end MinimaxAltRegret.Main


