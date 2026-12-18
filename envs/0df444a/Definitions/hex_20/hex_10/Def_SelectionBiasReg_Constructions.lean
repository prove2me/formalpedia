-- Prove2me | Definitions.hex_20.hex_10.Def_SelectionBiasReg_Constructions
-- name    : SelectionBiasReg_Constructions
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:59.917502+00:00
-- url     : https://prove2.me/theorems/201098af-abc1-5b81-88e8-fbf22bb794ed
-- title:
--   Constructions behind Theorems 5.1 and C.4: $S_\eta$, $Q_{\ge0}$, the classes $F,S,Q$ of Theorem C.4 and the rate of Lemma C.6
-- statement:
--   $S_\eta=\{s:\mathcal X\times\mathbb R\to[\eta,1]\}$; $Q_{\ge0}$ the densities vanishing on $(-\infty,0)$ and positive on $(0,1)$; $c=(1+\eta)/2$; $Q=1_{[0,1]}$ and $Q'=(\eta/c)1_{[0,1/2]}+(1/c)1_{(1/2,1]}$; $s_0\equiv c$ and $s_{step}$, equal to $\eta$, then $1$ on $(f_0(x)+1/2,f_0(x)+1]$, then $\eta$; $F=\{x\mapsto\langle w,x\rangle:\|w\|_2\le B\}$ on a set $\mathcal X$ with $\sup\|x\|_2\le R$, $BR\le1$; and the rate $R(\varepsilon)=\min\{2\eta^2\varepsilon/(c\max\{2BR,1\}),1/2\}$ with $R(0)=0$.
--
--   **Formalization Note.** $S_\eta$ consists of the measurable such selectors. The covariate law $D^\star$ is any probability measure on $\mathcal X$; the density and full support the paper also mentions are not used.
-- source:
--   Kher, Lee, Mehrotra and Zampetakis, Learning-Enabled Estimation: Tight Characterizations under Sample Selection Biases, arXiv:2609.38608v1, Remark C.1, p. 55; proof of Theorem 5.1, p. 56; proof of Theorem C.4, p. 58

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_ff.hex_e8.Def_SelectionBiasReg_Classical

open MeasureTheory ProbabilityTheory

namespace SelectionBiasReg

/-! # The constructions behind Theorems 5.1 and C.4

Kher, Lee, Mehrotra and Zampetakis, arXiv:2609.38608v1, Remark C.1 (p. 55), proof of Theorem 5.1
(p. 56), proof of Theorem C.4 (p. 58), Lemma C.7 (p. 59). -/

variable {X : Type*} [MeasurableSpace X]

/-- The selector class `S_η := {s : X × ℝ → [η, 1]}` of the proof of Theorem 5.1 (p. 56).

**Formalization Note.** Definition 4 requires selectors to be jointly measurable; `S_η` is
printed without that word and is taken to consist of the jointly measurable such functions
(encoding of the standing assumption). -/
def selectorsEta (η : ℝ) : Set (X → ℝ → ℝ) :=
  {s | Measurable (Function.uncurry s) ∧ ∀ x y, s x y ∈ Set.Icc η 1}

/-- The noise class `Q_{≥0} := {Q : supp(Q) ⊆ ℝ≥0 and Q(t) > 0 ∀ t ∈ (0, 1)}` (p. 56), by
densities: `q` vanishes on `(−∞, 0)` and is positive on `(0, 1)`. -/
def noisesNonneg : Set (ℝ → ℝ) :=
  {q | IsProbDensity q ∧ (∀ t, t < 0 → q t = 0) ∧ ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < q t}

/-- `c := (1 + η)/2 ∈ (η, 1)` (Remark C.1, proof of Theorem C.4). -/
noncomputable def cMid (η : ℝ) : ℝ := (1 + η) / 2

/-- The uniform density `Q(t) := 1{t ∈ [0, 1]}` (p. 58). -/
noncomputable def unifDensity : ℝ → ℝ :=
  (Set.Icc (0 : ℝ) 1).indicator 1

/-- The density `Q′(t) := (η/c) 1{t ∈ [0, 1/2]} + (1/c) 1{t ∈ (1/2, 1]}` (p. 58). -/
noncomputable def stepDensity (η : ℝ) : ℝ → ℝ :=
  fun t => η / cMid η * (Set.Icc (0 : ℝ) (1 / 2)).indicator 1 t +
    1 / cMid η * (Set.Ioc (1 / 2 : ℝ) 1).indicator 1 t

/-- The constant selector `s₀(x, y) := c` (p. 58). -/
noncomputable def constSelector (η : ℝ) : X → ℝ → ℝ :=
  fun _ _ => cMid η

open Classical in
/-- The step selector of p. 58: `s_step(x, y) = η` for `y ≤ f₀(x) + 1/2`, `= 1` for
`y ∈ (f₀(x) + 1/2, f₀(x) + 1]`, `= η` for `y > f₀(x) + 1`. -/
noncomputable def stepSelector (η : ℝ) (f₀ : X → ℝ) : X → ℝ → ℝ :=
  fun x y => if y ≤ f₀ x + 1 / 2 then η else if y ≤ f₀ x + 1 then 1 else η

variable {d : ℕ}

/-- The regressor class `F := {f_w(x) = ⟨w, x⟩ : ‖w‖₂ ≤ B}` on the covariate space
`X = Xs ⊆ ℝ^d` (p. 58). -/
def c4F (Xs : Set (Rd d)) (B : ℝ) : Set (Xs → ℝ) :=
  {f | ∃ w : Rd d, ‖w‖ ≤ B ∧ ∀ x : Xs, f x = inner ℝ w (x : Rd d)}

/-- The two-element selector class `S := {s₀, s_step}` (p. 58). -/
noncomputable def c4S (Xs : Set (Rd d)) (η : ℝ) (f₀ : Xs → ℝ) : Set (Xs → ℝ → ℝ) :=
  {constSelector η, stepSelector η f₀}

/-- The two-element noise class `Q := {Q, Q′}` (p. 58). -/
noncomputable def c4Q (η : ℝ) : Set (ℝ → ℝ) :=
  {unifDensity, stepDensity η}

/-- The rate function of Lemma C.6 (p. 58): `R(0) := 0` and
`R(ε) := min{(2η² / (c · max{2BR, 1})) ε, 1/2}` for `ε > 0`. -/
noncomputable def c4Rate (η B R : ℝ) (ε : ℝ) : ℝ :=
  if ε = 0 then 0 else min (2 * η ^ 2 / (cMid η * max (2 * B * R) 1) * ε) (1 / 2)

/-- The uniform distribution on `[a, b]`. -/
noncomputable def unifOn (a b : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 / (b - a)) • volume.restrict (Set.Icc a b)

/-- The hypotheses fixing the construction of Theorem C.4 (p. 58): `η ∈ (0, 1)`,
`sup_{x ∈ X} ‖x‖₂ ≤ R` with `R ≥ 0`, `B > 0` with `BR ≤ 1`, a reference regressor `f₀ ∈ F` and a
covariate law `D⋆` (a probability measure on `X`).

**Formalization Note.** The paper also says `D⋆` "has a density and supp(D⋆) = X"; no density is
specified for a general bounded `X ⊆ ℝ^d` and none of Lemmas C.5–C.8 uses either property, so they
are not required (a generalization). `R ≥ 0` is implicit in the radius bound (it only excludes
`R < 0`, which forces `X = ∅`). -/
structure C4Params (Xs : Set (Rd d)) (η R B : ℝ) (f₀ : Xs → ℝ) (Dstar : Measure Xs) : Prop where
  eta_pos : 0 < η
  eta_lt_one : η < 1
  radius_nonneg : 0 ≤ R
  norm_le : ∀ x ∈ Xs, ‖x‖ ≤ R
  B_pos : 0 < B
  BR_le_one : B * R ≤ 1
  f₀_mem : f₀ ∈ c4F Xs B
  prob : IsProbabilityMeasure Dstar

end SelectionBiasReg


