-- Prove2me | Definitions.hex_58.hex_cf.Def_IdentityTesting39_ExactRadius_Sec9Prior
-- name    : IdentityTesting39_ExactRadius_Sec9Prior
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T16:39:00.940581+00:00
-- url     : https://prove2.me/theorems/58cf96d7-212c-4a91-b057-555cfa2793de
-- title:
--   Two-point scalar laws and the deficit-preserving normalization of §9
-- statement:
--   Objects for the deficit-preserving prior of §9.
--
--   Let $q$ be a reference vector on a finite label set $\iota$. A **prepared two-point family** consists of lower points $\ell_i$, upper points $u_i$ and lower probabilities $\pi_i$: the scalar law of coordinate $i$ puts mass $\pi_i$ at $\ell_i$ and mass $1-\pi_i$ at $u_i$. The coordinates are drawn independently: `bernoulliProduct π` is the product law on $\{\mathrm{true},\mathrm{false}\}^\iota$ in which coordinate $i$ equals true (the lower point) with probability $\pi_i$, and `twoPointDraw ℓ u s` is the resulting vector $U$. Its mean is $r_i=\pi_i\ell_i+(1-\pi_i)u_i$ and its expected squared displacement is $w_i=\pi_i(\ell_i-q_i)^2+(1-\pi_i)(u_i-q_i)^2$.
--
--   The predicate `PreparedLaws q ε ℓ u π` records the outcome of the preparation in §9: for every $i$,
--
--   $$0\le \ell_i\le q_i\le u_i,\qquad \tfrac12\le\pi_i\le 1,\qquad (1-\pi_i)(u_i-q_i)\le \pi_i(q_i-\ell_i),$$
--
--   (the excess is at most the deficit, i.e. $r_i\le q_i$), the local amplitude bound $(u_i-\ell_i)^2\le 4w_i$ whenever $w_i<q_i^2/4$, and total deficit exactly $\sum_i\pi_i(q_i-\ell_i)=\varepsilon$.
--
--   For a nonnegative vector $U$ write $D=\sum_i(q_i-U_i)_+$ (total deficit) and $E=\sum_i(U_i-q_i)_+$ (total excess). The good event is $G=\{D\ge\varepsilon/2,\ E>0\}$, and the deficit-preserving normalization (18) is
--
--   $$p_i=\min(U_i,q_i)+\frac{D}{E}(U_i-q_i)_+\quad\text{on }G,\qquad p=q\ \text{ on }G^{c}.$$
--
--   These objects let the lower-bound prior of §9 be written as the push-forward of a finite product law.
-- source:
--   Zhijie Zheng, An Exact-Radius Convex Characterization of Discrete Identity Testing, STOC 2027 submission #39, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/39.pdf, §9 (printed pp.12–13, PDF pp.13–14), the minimum-variance laws of §5 display (8), and display (18)

import Definitions.hex_49.hex_d0.Def_IdentityTesting39_ExactRadius_PoissonExperiments

open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

namespace IdentityTesting39.ExactRadius

/-- §9: independent coordinate selectors; coordinate `i` is `true` (the lower support point)
with probability `π i` and `false` (the upper support point) with probability `1 - π i`. -/
def bernoulliProduct {ι : Type} [Fintype ι] (π : ι → ℝ) : Measure (ι → Bool) :=
  Measure.pi (fun i => ENNReal.ofReal (π i) • Measure.dirac true +
    ENNReal.ofReal (1 - π i) • Measure.dirac false)

/-- The draw of the independent two-point scalar laws: lower point `ℓ i` or upper point `u i`. -/
def twoPointDraw {ι : Type} (ℓ u : ι → ℝ) (s : ι → Bool) : ι → ℝ :=
  fun i => if s i then ℓ i else u i

/-- Mean `r_i` of the two-point law. -/
def twoPointMean {ι : Type} (ℓ u π : ι → ℝ) (i : ι) : ℝ :=
  π i * ℓ i + (1 - π i) * u i

/-- Expected squared displacement `w_i = E(U_i - q_i)^2` of the two-point law. -/
def twoPointDisplacement {ι : Type} (q ℓ u π : ι → ℝ) (i : ι) : ℝ :=
  π i * (ℓ i - q i) ^ 2 + (1 - π i) * (u i - q i) ^ 2

/-- §9, first paragraph: prepared nonnegative scalar laws. Each is a two-point law with lower
point `ℓ i ≤ q i ≤ u i`, lower probability at least one half, mean at most `q i` (excess at most
deficit), local amplitude control, and total deficit exactly `ε`. -/
def PreparedLaws {ι : Type} [Fintype ι] (q : ι → ℝ) (ε : ℝ) (ℓ u π : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ ℓ i ∧ ℓ i ≤ q i ∧ q i ≤ u i ∧ 1/2 ≤ π i ∧ π i ≤ 1 ∧
    (1 - π i) * (u i - q i) ≤ π i * (q i - ℓ i) ∧
    (twoPointDisplacement q ℓ u π i < q i ^ 2 / 4 →
      (u i - ℓ i) ^ 2 ≤ 4 * twoPointDisplacement q ℓ u π i)) ∧
  ∑ i, π i * (q i - ℓ i) = ε

/-- Total deficit `D = Σ (q_i - U_i)_+`. -/
def totalDeficit {ι : Type} [Fintype ι] (q U : ι → ℝ) : ℝ := ∑ i, max (q i - U i) 0

/-- Total excess `E = Σ (U_i - q_i)_+`. -/
def totalExcess {ι : Type} [Fintype ι] (q U : ι → ℝ) : ℝ := ∑ i, max (U i - q i) 0

/-- The good event `G = {D ≥ ε/2, E > 0}` of §9.2. -/
def GoodNormalization {ι : Type} [Fintype ι] (q : ι → ℝ) (ε : ℝ) (U : ι → ℝ) : Prop :=
  ε / 2 ≤ totalDeficit q U ∧ 0 < totalExcess q U

/-- (18): keep the clipped part and rescale the excess to total `D`; the reference off `G`. -/
def deficitNormalization {ι : Type} [Fintype ι] (q : ι → ℝ) (ε : ℝ) (U : ι → ℝ) : ι → ℝ := by
  classical
  exact if GoodNormalization q ε U then
    fun i => min (U i) (q i) + totalDeficit q U / totalExcess q U * max (U i - q i) 0
  else q

end IdentityTesting39.ExactRadius


