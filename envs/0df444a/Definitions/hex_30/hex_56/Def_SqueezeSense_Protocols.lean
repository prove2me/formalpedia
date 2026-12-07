-- Prove2me | Definitions.hex_30.hex_56.Def_SqueezeSense_Protocols
-- name    : SqueezeSense_Protocols
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:38:08.228457+00:00
-- url     : https://prove2.me/theorems/3056ded9-bdf4-5ab4-8052-c66ad3dccbea
-- title:
--   Explicit protocols of Tables I–V and Section I.2.a, unit-time readout, and the computational-time cost model
-- statement:
--   **Explicit protocols.** A *readout protocol* performs a fixed list of experiments back to back from time $0$, reduces each outcome to one bit by an elementary test (a half-plane test or the window test $y_0\in\bigcup_{k\in\mathbb Z}[2k-\tfrac12,2k+\tfrac12)$), and decodes the bit string.
--
--   1. **Table I:** $nT$ unit readouts (zero-mean state of covariance $\mathrm{diag}(z^{-2},z^2)$, one unit of evolution, position homodyne), $n=\lceil 8\exp(4e^{-z^2/4}T)\log(3\cdot2^T)\rceil$, bit $=[\text{outcome}>1/2]$; output a non-zero $r'$ maximizing $Y_r=\#\{j:\tilde x^{(j)}\cdot r\equiv0\}$ if $Y_{r'}\ge \frac n2+\frac n4e^{-2e^{-z^2/4}T}$, else $0$.
--   2. **Table II:** $n=25T$ blocks; if the $\mathbb F_2$-rank of $\tilde x^{(1)},\dots,\tilde x^{(n)}$ is $T-1$, output the non-zero solution of $\tilde x^{(j)}\cdot\tilde s\equiv0$, else $0$.
--   3. **Table III:** $n=\lceil8\exp(4e^{-z^2/4}T)\log3\rceil$ blocks; after the reveal, answer $\bar s$ iff $Y_{\bar s}\ge\frac n2+\frac n4e^{-2e^{-z^2/4}T}$.
--   4. **Table IV** (revealed $\bar s$, $z=1$): $n=\lceil2000\log3\rceil$ block experiments from the vacuum with $R_{\pi/2}$ / $R_{-\pi/2}$ around every bin with $\bar s_i=0$ and one position homodyne; answer $\bar s$ iff the fraction of outcomes in the window set is $\ge(\frac12+0.55)/2$.
--   5. **Table V:** $nT$ unit readouts with $n=\lceil9/D\rceil$, $D=(1-e^{-z^2/4})^{2T}\|p-q\|_1^2$, bit $=[\text{outcome}<0]$; answer $p$ iff $\prod_jQ_p(\tilde x^{(j)})\ge\prod_jQ_q(\tilde x^{(j)})$, with $Q_p$ the noisy one-block law (J4) and flip probability $\varepsilon$ (J3).
--   6. **Improved protocol (Section I.2.a):** per block, a uniform trial string $\tilde x$ (from coins), $R_\pi$ and $R_\pi^\dagger$ around the bins with $\tilde x_i=1$, one homodyne outcome $R$; keep $\tilde x$ iff $R+|\tilde x|\le-\log(4T)/(2z^2)$; output $0$ if nothing is kept, else the unique non-zero $r$ with $Y_r\ge5m/8$, else $0$. The block count of Theorem 53 is $n=\lceil64\log(3\cdot2^T)/p_0\rceil$ with $p_0$ from (I27).
--   7. **Unit-time readout law:** outcomes $R_i\sim\mathcal N[m_i,1/2]$ independent given the signal (I1 with $z=1$).
--   8. **Computational time** (declared cost model for Definition 12): sensing time $+$ one elementary operation per outcome test $+$ the number of steps of a Mathlib multi-stack Turing machine (`Turing.FinTM2`) that outputs the answer from an advice string of the protocol's constants, the revealed $\bar s$ (Problem 17 only) and the bits.
--
--   **Formalization Note** The paper fixes no cost model for computational time; the one above counts exactly the operations of its post-processing.
-- source:
--   arXiv:2609.38678v1, Table I (p. 97), Table II (p. 102), Section I.2.a (pp. 105-106), Table III (p. 113), Table IV (p. 116), Table V (p. 120), Eqs. (I1), (I27), (J3)-(J5); Definitions 12-13 (p. 39)

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_b0.hex_c0.Def_SqueezeSense_GaussProtocol

/-!
# Explicit protocols (Tables I–V, Section I.2.a) and the computational-time cost model

Appendices I and J of arXiv:2609.38678v1. All explicit protocols prepare states, apply controls and
measure only at integer times. A *readout protocol* performs a fixed list of experiments back to
back from time `0`, reduces each outcome to one bit by an elementary test, and applies a decoder to
the resulting bit string.

Computational time (Definition 12 leaves the cost model informal; this is the declared reading):
sensing time `S`, plus one elementary operation per outcome test, plus the number of steps of a
multi-stack Turing machine (Mathlib's `Turing.FinTM2`) that computes the decoder's output from
the bit string, preceded by an advice string fixed by the protocol (its numerical constants) and,
for Problem 17, by the revealed string `s̄`.
-/

namespace SqueezeSense

open MeasureTheory ProbabilityTheory

/-! ### Readout protocols -/

/-- An elementary test reducing one outcome `y ∈ ℝ²` to a bit: a half-plane test
`c₀ y₀ + c₁ y₁ > c`, or the window test `y₀ ∈ ⋃_{k ∈ ℤ} [2k - 1/2, 2k + 1/2)` of Table IV. -/
inductive BitTest
  | half (c₀ c₁ c : ℝ)
  | window

/-- Evaluation of an elementary test. -/
noncomputable def BitTest.eval : BitTest → E2 → Bool
  | .half c₀ c₁ c, y => decide (c < c₀ * y 0 + c₁ * y 1)
  | .window, y => decide (⌊y 0 + 1 / 2⌋ % 2 = 0)

/-- The tree of a readout protocol: the experiments `exps` back to back, each outcome reduced to a
bit by `test`, and the bit string decoded by `dec`. -/
noncomputable def readoutTree {α : Type} (test : BitTest) : List GaussExp → (List Bool → α) → GTree α
  | [], dec => GTree.stop (dec [])
  | e :: es, dec => GTree.exp e fun y => readoutTree test es fun bs => dec (test.eval y :: bs)

/-- The unit-time readout experiment: zero-mean pure state with covariance `diag(z⁻², z²)`
(squeezing `z`), one unit of free evolution, position homodyne measurement. By (I1) its outcome is
`N[m_i, 1/(2z²)]` on a complete unit bin. -/
noncomputable def unitReadoutExp (z : ℝ) : GaussExp :=
  { dur := 1, mean0 := 0, nu := 0, theta := 0, sq := z, ctrls := [], meas := .homodyne 0 }

/-- The `j`-th block `x̃^{(j)}` of a bit string read block by block. -/
def blockBits (T : ℕ) (bs : List Bool) (j : ℕ) : Fin T → Bool := fun i => bs.getD (j * T + i) false

/-- `Y_r = #{j < n : x̃^{(j)} · r ≡ 0}`. -/
def countEven (T n : ℕ) (bs : List Bool) (r : Fin T → Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin n => dotOdd (blockBits T bs j) r = false).card

/-! ### Table I -/

/-- The number of blocks `n = ⌈8 exp(4 e^{-z²/4} T) log(3·2^T)⌉` of Table I. -/
noncomputable def nTableI (T : ℕ) (z : ℝ) : ℕ :=
  ⌈8 * Real.exp (4 * Real.exp (-z ^ 2 / 4) * T) * Real.log (3 * 2 ^ T)⌉₊

/-- A tie-breaking rule for step 17 of Table I: it returns a non-zero `r'` maximizing `Y_r` over
the non-zero strings. -/
def IsMaxPick {T : ℕ} (pick : ((Fin T → Bool) → ℕ) → (Fin T → Bool)) : Prop :=
  ∀ Y : (Fin T → Bool) → ℕ, pick Y ≠ zeroStr T ∧ ∀ r, r ≠ zeroStr T → Y r ≤ Y (pick Y)

/-- The decoder of Table I (steps 16–22). -/
noncomputable def decTableI (T n : ℕ) (z : ℝ) (pick : ((Fin T → Bool) → ℕ) → (Fin T → Bool))
    (bs : List Bool) : Fin T → Bool :=
  let Y := countEven T n bs
  if (n : ℝ) / 2 + (n : ℝ) / 4 * Real.exp (-2 * Real.exp (-z ^ 2 / 4) * T) ≤ (Y (pick Y) : ℝ)
  then pick Y else zeroStr T

/-- The protocol of Table I (threshold `1/2` on each position-homodyne outcome). -/
noncomputable def tableI (T : ℕ) (z : ℝ) (pick : ((Fin T → Bool) → ℕ) → (Fin T → Bool)) :
    GTree (Fin T → Bool) :=
  readoutTree (.half 1 0 (1 / 2)) (List.replicate (nTableI T z * T) (unitReadoutExp z))
    (decTableI T (nTableI T z) z pick)

/-! ### Table II -/

/-- The rows `x̃^{(j)}` as vectors over `𝔽₂`. -/
def rowsF2 (T n : ℕ) (bs : List Bool) (j : Fin n) : Fin T → ZMod 2 :=
  fun i => if blockBits T bs j i then 1 else 0

/-- The decoder of Table II: if the `𝔽₂`-rank of `x̃^{(1)}, …, x̃^{(n)}` is `T - 1`, output the
(unique) non-zero solution `s̃` of `x̃^{(j)} · s̃ ≡ 0` for all `j`; otherwise output `0`. -/
noncomputable def decTableII (T n : ℕ) (bs : List Bool) : Fin T → Bool :=
  if Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (rowsF2 T n bs))) = T - 1 then
    (if h : ∃ s : Fin T → Bool, s ≠ zeroStr T ∧ ∀ j : Fin n, dotOdd (blockBits T bs j) s = false
      then Classical.choose h else zeroStr T)
  else zeroStr T

/-- The protocol of Table II (`n = 25 T` blocks). -/
noncomputable def tableII (T : ℕ) (z : ℝ) : GTree (Fin T → Bool) :=
  readoutTree (.half 1 0 (1 / 2)) (List.replicate (25 * T * T) (unitReadoutExp z))
    (decTableII T (25 * T))

/-! ### Table III -/

/-- The number of blocks `n = ⌈8 exp(4 e^{-z²/4} T) log 3⌉` of Table III. -/
noncomputable def nTableIII (T : ℕ) (z : ℝ) : ℕ :=
  ⌈8 * Real.exp (4 * Real.exp (-z ^ 2 / 4) * T) * Real.log 3⌉₊

/-- The decoder of Table III: after the reveal of `s̄`, answer "`s = s̄`" iff
`Y_{s̄} ≥ n/2 + (n/4) exp(-2 e^{-z²/4} T)`. -/
noncomputable def decTableIII (T n : ℕ) (z : ℝ) (bs : List Bool) (sbar : Fin T → Bool) : Bool :=
  decide ((n : ℝ) / 2 + (n : ℝ) / 4 * Real.exp (-2 * Real.exp (-z ^ 2 / 4) * T) ≤
    (countEven T n bs sbar : ℝ))

/-- The protocol of Table III. -/
noncomputable def tableIII (T : ℕ) (z : ℝ) : GTree ((Fin T → Bool) → Bool) :=
  readoutTree (.half 1 0 (1 / 2)) (List.replicate (nTableIII T z * T) (unitReadoutExp z))
    (decTableIII T (nTableIII T z) z)

/-! ### Table IV -/

/-- The block experiment of Table IV for the revealed `s̄`: vacuum input; for every bin `i` with
`s̄_i = 0`, a rotation by `π/2` at the start of the bin and by `-π/2` at its end; position
homodyne at the end of the block. -/
noncomputable def tableIVExp (T : ℕ) (sbar : Fin T → Bool) : GaussExp :=
  { dur := T, mean0 := 0, nu := 0, theta := 0, sq := 1,
    ctrls := (List.finRange T).flatMap fun i =>
      if sbar i then [] else [⟨i, Real.pi / 2, 0⟩, ⟨(i : ℝ) + 1, -(Real.pi / 2), 0⟩],
    meas := .homodyne 0 }

/-- The number of blocks `n = ⌈2000 log 3⌉` of Table IV. -/
noncomputable def nTableIV : ℕ := ⌈2000 * Real.log 3⌉₊

/-- The decoder of Table IV: answer "`s = s̄`" iff `(1/n) Σ_j Y_j ≥ (1/2 + 0.55)/2`. -/
noncomputable def decTableIV (n : ℕ) (bs : List Bool) : Bool :=
  decide ((1 / 2 + 0.55) / 2 ≤ ((bs.count true : ℕ) : ℝ) / n)

/-- The protocol of Table IV (no squeezing). -/
noncomputable def tableIV (T : ℕ) (sbar : Fin T → Bool) : GTree Bool :=
  readoutTree .window (List.replicate nTableIV (tableIVExp T sbar)) (decTableIV nTableIV)

/-! ### Table V -/

/-- The bit-flip probability (J3): `ε = E_{b ∼ Unif[1/2,3/2]} Pr[N(0, 1/(2z²)) > b]`. -/
noncomputable def epsJ3 (z : ℝ) : ℝ :=
  ∫ b, (gaussianReal 0 (Real.toNNReal (1 / (2 * z ^ 2))) (Set.Ioi b)).toReal ∂(ampLaw : Measure ℝ)

/-- The one-block output law `Q_p(y) = E_{x ∼ p} Π_i P_ε(y_i | x_i)` of the noisy readout (J4). -/
noncomputable def noisyBlockLaw {T : ℕ} (ε : ℝ) (p : PMF (Fin T → Bool)) (y : Fin T → Bool) : ℝ :=
  ∑ x, (p x).toReal * ∏ i, (if y i = x i then 1 - ε else ε)

/-- `D = (1 - e^{-z²/4})^{2T} ‖p - q‖₁²` (proof of Theorem 58). -/
noncomputable def DTableV {T : ℕ} (z : ℝ) (p q : PMF (Fin T → Bool)) : ℝ :=
  (1 - Real.exp (-z ^ 2 / 4)) ^ (2 * T) * l1Dist p q ^ 2

/-- The number of blocks `n = ⌈9 / D⌉` of Table V. -/
noncomputable def nTableV {T : ℕ} (z : ℝ) (p q : PMF (Fin T → Bool)) : ℕ := ⌈9 / DTableV z p q⌉₊

/-- The decoder of Table V: answer `p` (`false`) iff `Π_j Q_p(x̃^{(j)}) ≥ Π_j Q_q(x̃^{(j)})`. -/
noncomputable def decTableV {T : ℕ} (z : ℝ) (p q : PMF (Fin T → Bool)) (n : ℕ) (bs : List Bool) :
    Bool :=
  decide ¬ (∏ j : Fin n, noisyBlockLaw (epsJ3 z) q (blockBits T bs j) ≤
    ∏ j : Fin n, noisyBlockLaw (epsJ3 z) p (blockBits T bs j))

/-- The protocol of Table V (bit `1` iff the position outcome is negative). -/
noncomputable def tableV {T : ℕ} (z : ℝ) (p q : PMF (Fin T → Bool)) : GTree Bool :=
  readoutTree (.half (-1) 0 0) (List.replicate (nTableV z p q * T) (unitReadoutExp z))
    (decTableV z p q (nTableV z p q))

/-! ### The improved coherent protocol of Section I.2.a -/

/-- Draw `k` fair bits from internal randomness (bit `= [u₀ < 1/2]` for a coin `u ∈ [0,1]²`). -/
noncomputable def coinBits {α : Type} : ℕ → (List Bool → GTree α) → GTree α
  | 0, c => c []
  | k + 1, c => GTree.coin fun y => coinBits k fun l => c (decide (y 0 < 1 / 2) :: l)

/-- The block experiment of Section I.2.a for the trial string `x̃`: zero-mean input with covariance
`diag(z⁻², z²)`; for every bin `i` with `x̃_i = 1`, `R_π` at its start and `R_π† = R_{-π}` at its
end; one position homodyne measurement at the end of the block. -/
noncomputable def improvedExp (z : ℝ) (T : ℕ) (xt : Fin T → Bool) : GaussExp :=
  { dur := T, mean0 := 0, nu := 0, theta := 0, sq := z,
    ctrls := (List.finRange T).flatMap fun i =>
      if xt i then [⟨i, Real.pi, 0⟩, ⟨(i : ℝ) + 1, -Real.pi, 0⟩] else [],
    meas := .homodyne 0 }

/-- The decoder of Section I.2.a: with `m` retained trial strings, output `0` if `m = 0`; otherwise
the unique non-zero `r` with `Y_r ≥ 5m/8`, or `0` if there is no unique such string. -/
noncomputable def decImproved (T : ℕ) (L : List (Fin T → Bool)) : Fin T → Bool :=
  let Y : (Fin T → Bool) → ℕ := fun r => (L.filter fun x => dotOdd x r = false).length
  let C := (nonzeroStrs T).filter fun r => 5 * (L.length : ℝ) / 8 ≤ (Y r : ℝ)
  if L.length = 0 then zeroStr T
  else if h : C.card = 1 then Classical.choose (Finset.card_eq_one.mp h) else zeroStr T

/-- The improved protocol with `n` blocks: in each block draw `x̃` uniformly, perform the block
experiment with outcome `R`, and retain `x̃` iff `y = R + |x̃| ≤ -log(4T)/(2z²)` (I23). -/
noncomputable def improvedTree (z : ℝ) (T : ℕ) : ℕ → List (Fin T → Bool) → GTree (Fin T → Bool)
  | 0, L => GTree.stop (decImproved T L)
  | n + 1, L => coinBits T fun l =>
      GTree.exp (improvedExp z T fun i => l.getD i false) fun y =>
        improvedTree z T n
          (if y 0 + (hw (fun i : Fin T => l.getD i false) : ℝ) ≤ -Real.log (4 * T) / (2 * z ^ 2)
            then (fun i : Fin T => l.getD i false) :: L else L)

/-- The acceptance lower bound `p₀` of (I27). -/
noncomputable def p0Improved (T : ℕ) (z : ℝ) : ℝ :=
  (2 : ℝ)⁻¹ ^ T * Real.exp (-(Real.log (4 * T)) ^ 2 / (4 * z ^ 2)) /
    (Real.sqrt (2 * Real.pi) * (1 + Real.log (4 * T) / (Real.sqrt 2 * z)))

/-- The block count of the proof of Theorem 53: `n = ⌈64 log(3·2^T) / p₀⌉`. -/
noncomputable def nImproved (T : ℕ) (z : ℝ) : ℕ :=
  ⌈64 * Real.log (3 * 2 ^ T) / p0Improved T z⌉₊

/-! ### Unit-time readout (Theorem 54) -/

/-- Joint law of the unit-time readout outcomes `R_i ∼ N[m_i, 1/2]` (I1 with `z = 1`, independent
given the signal) on the first `L` unit bins, when the coefficient sequence has law `law`. -/
noncomputable def unitReadoutLaw (L : ℕ) (law : Measure (ℕ → ℝ)) : Measure (Fin L → ℝ) :=
  law.bind fun m => Measure.pi fun i : Fin L => gaussianReal (m i) (1 / 2 : NNReal)

/-! ### Computational time -/

/-- The Mathlib `FinTM2` machine `tm` (with Boolean input and output alphabets via `ein`, `eout`)
outputs `out` on input `inp` within `steps` steps. -/
def TMOutputsWithin (tm : Turing.FinTM2) (ein : tm.Γ tm.k₀ ≃ Bool) (eout : tm.Γ tm.k₁ ≃ Bool)
    (inp out : List Bool) (steps : ℕ) : Prop :=
  Nonempty (Turing.TM2OutputsInTime tm (inp.map ein.symm) (some (out.map eout.symm)) steps)

/-- Computational time at most `C` (declared cost model): for all instances `i` of the revealed
side information and all bit strings `bs` of the `nBits` tested outcomes, the machine outputs
`output i bs` on `input i bs` within a common number `steps` of steps, and
`S + nBits + steps ≤ C` (sensing time, one elementary operation per outcome test, decoding). -/
def CompTimeLe {ι : Type} (S : ℝ) (nBits : ℕ) (input output : ι → List Bool → List Bool)
    (tm : Turing.FinTM2) (ein : tm.Γ tm.k₀ ≃ Bool) (eout : tm.Γ tm.k₁ ≃ Bool) (C : ℝ) : Prop :=
  ∃ steps : ℕ, (∀ i bs, bs.length = nBits → TMOutputsWithin tm ein eout (input i bs) (output i bs) steps) ∧
    S + nBits + steps ≤ C

end SqueezeSense


