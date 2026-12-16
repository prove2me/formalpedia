-- Prove2me | Definitions.hex_89.hex_de.Def_Chemotaxis_HigherDim_Existence_Base
-- name    : Chemotaxis_HigherDim_Existence_Base
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:56:03.917783+00:00
-- url     : https://prove2.me/theorems/89de66b7-8821-5468-9cb6-f50e6b65c277
-- title:
--   Supremum and Hölder regularity on the domain closure
-- statement:
--   For $\Omega\subseteq\mathbb R^n$, the scalar data space is the Banach space of bounded continuous real-valued functions on $\overline\Omega$. Each datum has an ambient representative that agrees with it on $\overline\Omega$ and is zero elsewhere. Conversely, an ambient scalar function that is continuous relative to $\overline\Omega$ and bounded there in absolute value defines an element of the data space by restriction. The auxiliary restriction facts give continuity and bounded diameter on the closure. For a smooth bounded domain, compactness of the closure supplies the absolute value bound from relative continuity alone.
--
--   For an ambient function $f$ with values in a normed additive group and an exponent $\theta\in\mathbb R$, the supremum norm and Hölder seminorm are
--   $$
--   \|f\|_\infty=\sup\bigl(\{0\}\cup\{\|f(x)\|\mid x\in\overline\Omega\}\bigr),\qquad [f]_\theta=\sup\left(\{0\}\cup\left\{\frac{\|f(x)-f(y)\|}{\|x-y\|^\theta}\mid x,y\in\overline\Omega,\ x\ne y\right\}\right).
--   $$
--   Finiteness means that the corresponding defining set is bounded above. The Hölder norm is $\|f\|_\infty+[f]_\theta$. For real normed-space targets, the first derivative is the Fréchet derivative relative to the closure and the second is obtained by differentiating the first derivative map relative to the same closure. The first-order norm sums the supremum norms of the value and first derivative. The second-order norm adds the supremum norm of the second derivative, while the first-order Hölder norm adds the Hölder seminorm of the first derivative to the first-order norm. Hölder regularity requires relative continuity and finiteness of both defining suprema. First-order classical regularity requires continuous differentiability relative to the closure and finite value and first-derivative suprema.
--
--   These definitions provide the scalar data space and the concrete norms for estimates on closure values and derivative traces. Coordinate derivatives, the gradient, and the Laplacian give the corresponding differential quantities. Auxiliary compatibility facts relate the ambient representative to the data norm, identify the relative derivative and Laplacian with their ordinary counterparts where applicable, and record agreement of derivative traces under agreement on the closure.
-- source:
--   Chemotaxis/HigherDim/Existence/Base.lean, lines 19-265, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_8c.hex_45.Def_Chemotaxis_HigherDim_SmoothDomain
import Mathlib

set_option maxSynthPendingDepth 3

section
open MeasureTheory Set Filter Topology Laplacian
open scoped ContDiff BigOperators
namespace Chemotaxis.HigherDim.Existence
noncomputable section
/-- The ambient Euclidean space. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
/-- An ambient scalar function. -/
abbrev Scalar (n : ℕ) := E n → ℝ
/-- The Banach space of bounded continuous values on the closure. -/
abbrev KFun {n : ℕ} (Ω : Set (E n)) :=
  BoundedContinuousFunction (↥(closure Ω)) ℝ
instance {n : ℕ} (Ω : Set (E n)) : IsAddApply (KFun Ω) (↥(closure Ω)) ℝ where
  add_apply _ _ _ := rfl
instance {n : ℕ} (Ω : Set (E n)) : IsSubApply (KFun Ω) (↥(closure Ω)) ℝ where
  sub_apply _ _ _ := rfl
instance {n : ℕ} (Ω : Set (E n)) : IsNegApply (KFun Ω) (↥(closure Ω)) ℝ where
  neg_apply _ _ := rfl
/-- Real scalars act on operators of the value space by multiplying the norm. -/
instance {n : ℕ} (Ω : Set (E n)) : NormSMulClass ℝ (KFun Ω →L[ℝ] KFun Ω) :=
  @NormedSpace.toNormSMulClass ℝ (KFun Ω →L[ℝ] KFun Ω) _ _ ContinuousLinearMap.toNormedSpace
/-- The zero ambient representative of a function on the closure. -/
noncomputable def ambient {n : ℕ} (Ω : Set (E n)) (f : KFun Ω) : Scalar n := by
  classical
  exact fun x => if hx : x ∈ closure Ω then f ⟨x, hx⟩ else 0
/-- Restriction of a relatively continuous function is continuous. -/
theorem continuous_restrict {n : ℕ} {Ω : Set (E n)} {f : Scalar n}
    (hf : ContinuousOn f (closure Ω)) :
    Continuous (fun x : ↥(closure Ω) => f x) := by
  exact continuousOn_iff_continuous_domRestrict.mp hf
/-- A value bound supplies the bounded-diameter field of a bounded continuous map. -/
theorem bounded_restrict {n : ℕ} {Ω : Set (E n)} {f : Scalar n}
    (hf : ∃ C : ℝ, ∀ x ∈ closure Ω, |f x| ≤ C) :
    ∃ C : ℝ, ∀ x y : ↥(closure Ω), dist (f x) (f y) ≤ C := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨2 * C, ?_⟩
  intro x y
  calc
    dist (f x) (f y) ≤ ‖f x‖ + ‖f y‖ := dist_le_norm_add_norm _ _
    _ = |f x| + |f y| := by rw [Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ C + C := add_le_add (hC x x.property) (hC y y.property)
    _ = 2 * C := (two_mul C).symm
/-- Form a bounded continuous restriction using explicit proofs. -/
noncomputable def ofAmbient {n : ℕ} (Ω : Set (E n)) (f : Scalar n)
    (hc : ContinuousOn f (closure Ω))
    (hb : ∃ C : ℝ, ∀ x ∈ closure Ω, |f x| ≤ C) : KFun Ω :=
  { toFun := fun x => f x
    continuous_toFun := continuous_restrict hc
    map_bounded' := bounded_restrict hb }
/-- Continuous data on the compact closure are bounded. -/
theorem bounded_of_continuousOn {n : ℕ} {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) {f : Scalar n}
    (hf : ContinuousOn f (closure Ω)) :
    ∃ C : ℝ, ∀ x ∈ closure Ω, |f x| ≤ C := by
  have hK : IsCompact (closure Ω) := hΩ.isBounded.isCompact_closure
  obtain ⟨C, hC⟩ := hK.bddAbove_image hf.norm
  refine ⟨C, ?_⟩
  intro x hx
  have hmem : ‖f x‖ ∈ (fun y => ‖f y‖) '' closure Ω :=
    Set.mem_image_of_mem _ hx
  have hle : ‖f x‖ ≤ C := hC hmem
  simpa only [Real.norm_eq_abs] using hle
/-- Restrict continuous ambient data on the fixed smooth bounded domain. -/
noncomputable def restrictContinuous {n : ℕ} {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) (f : Scalar n)
    (hf : ContinuousOn f (closure Ω)) : KFun Ω :=
  ofAmbient Ω f hf (bounded_of_continuousOn hΩ hf)
/-- The representative has the prescribed values on the closure. -/
theorem ambient_apply {n : ℕ} {Ω : Set (E n)} (f : KFun Ω)
    {x : E n} (hx : x ∈ closure Ω) :
    ambient Ω f x = f ⟨x, hx⟩ := by
  classical
  simp [ambient, hx]
/-- Norm values, with zero inserted to make the set nonempty. -/
def normValues {n : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    (Ω : Set (E n)) (f : E n → Y) : Set ℝ :=
  insert 0 {r | ∃ x ∈ closure Ω, r = ‖f x‖}
/-- Finiteness of the value supremum. -/
def ValuesBounded {n : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    (Ω : Set (E n)) (f : E n → Y) : Prop :=
  BddAbove (normValues Ω f)
/-- The real-valued supremum norm, used together with its finiteness predicate. -/
noncomputable def supNorm {n : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    (Ω : Set (E n)) (f : E n → Y) : ℝ :=
  sSup (normValues Ω f)
/-- Hölder quotients, with zero inserted. -/
def holderValues {n : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    (Ω : Set (E n)) (θ : ℝ) (f : E n → Y) : Set ℝ :=
  insert 0 {r | ∃ x ∈ closure Ω, ∃ y ∈ closure Ω,
    x ≠ y ∧ r = ‖f x - f y‖ / ‖x - y‖ ^ θ}
/-- Finiteness of the Hölder seminorm. -/
def HolderFinite {n : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    (Ω : Set (E n)) (θ : ℝ) (f : E n → Y) : Prop :=
  BddAbove (holderValues Ω θ f)
/-- The real-valued Hölder seminorm. -/
noncomputable def holderSeminorm {n : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    (Ω : Set (E n)) (θ : ℝ) (f : E n → Y) : ℝ :=
  sSup (holderValues Ω θ f)
/-- The value norm plus Hölder seminorm. -/
noncomputable def holderNorm {n : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    (Ω : Set (E n)) (θ : ℝ) (f : E n → Y) : ℝ :=
  supNorm Ω f + holderSeminorm Ω θ f
/-- First derivative within the closure. -/
noncomputable def dWithin {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Ω : Set (E n)) (f : E n → Y) (x : E n) : E n →L[ℝ] Y :=
  fderivWithin ℝ f (closure Ω) x
/-- Derivative of the first derivative trace, within the closure. -/
noncomputable def d2Within {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Ω : Set (E n)) (f : E n → Y) (x : E n) :
    E n →L[ℝ] (E n →L[ℝ] Y) :=
  fderivWithin ℝ (dWithin Ω f) (closure Ω) x
/-- The concrete first-order norm. -/
noncomputable def c1Norm {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Ω : Set (E n)) (f : E n → Y) : ℝ :=
  supNorm Ω f + supNorm Ω (dWithin Ω f)
/-- The concrete second-order norm. -/
noncomputable def c2Norm {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Ω : Set (E n)) (f : E n → Y) : ℝ :=
  c1Norm Ω f + supNorm Ω (d2Within Ω f)
/-- The first-order Hölder norm. -/
noncomputable def c1HolderNorm {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Ω : Set (E n)) (θ : ℝ) (f : E n → Y) : ℝ :=
  c1Norm Ω f + holderSeminorm Ω θ (dWithin Ω f)
/-- Continuous bounded Hölder values. -/
def HolderRegular {n : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    (Ω : Set (E n)) (θ : ℝ) (f : E n → Y) : Prop :=
  ContinuousOn f (closure Ω) ∧ ValuesBounded Ω f ∧ HolderFinite Ω θ f
/-- First-order classical regularity with the finite suprema used by its norm. -/
def C1Regular {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Ω : Set (E n)) (f : E n → Y) : Prop :=
  ContDiffOn ℝ 1 f (closure Ω) ∧ ValuesBounded Ω f ∧
    ValuesBounded Ω (dWithin Ω f)
/-- Second-order classical regularity with all required finite suprema. -/
def C2Regular {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Ω : Set (E n)) (f : E n → Y) : Prop :=
  ContDiffOn ℝ 2 f (closure Ω) ∧ ValuesBounded Ω f ∧
    ValuesBounded Ω (dWithin Ω f) ∧ ValuesBounded Ω (d2Within Ω f)
/-- First derivatives with a finite Hölder seminorm. -/
def C1HolderRegular {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Ω : Set (E n)) (θ : ℝ) (f : E n → Y) : Prop :=
  C1Regular Ω f ∧ HolderFinite Ω θ (dWithin Ω f)
/-- Coordinate basis vectors. -/
def basisVector {n : ℕ} (i : Fin n) : E n :=
  EuclideanSpace.single i (1 : ℝ)
/-- The gradient represented by the within derivative. -/
noncomputable def gradWithin {n : ℕ} (Ω : Set (E n)) (f : Scalar n)
    (x : E n) : E n :=
  ∑ i : Fin n, (dWithin Ω f x (basisVector i)) • basisVector i
/-- The trace of the second within derivative. -/
noncomputable def lapWithin {n : ℕ} (Ω : Set (E n)) (f : Scalar n)
    (x : E n) : ℝ :=
  ∑ i : Fin n, d2Within Ω f x (basisVector i) (basisVector i)
/-- The concrete value norm agrees with the existing Banach norm. -/
theorem supNorm_ambient {n : ℕ} (Ω : Set (E n)) (f : KFun Ω) :
    ValuesBounded Ω (ambient Ω f) ∧ supNorm Ω (ambient Ω f) = ‖f‖ := by
  have hb : ∀ r ∈ normValues Ω (ambient Ω f), r ≤ ‖f‖ := by
    intro r hr
    change r ∈ insert 0 {v | ∃ x ∈ closure Ω, v = ‖ambient Ω f x‖} at hr
    rcases Set.mem_insert_iff.mp hr with hr | hr
    · rw [hr]
      exact norm_nonneg _
    · obtain ⟨x, hx, rfl⟩ := hr
      rw [ambient_apply f hx]
      exact BoundedContinuousFunction.norm_coe_le_norm f ⟨x, hx⟩
  have hbd : ValuesBounded Ω (ambient Ω f) := ⟨‖f‖, hb⟩
  have hz : (0 : ℝ) ∈ normValues Ω (ambient Ω f) := Set.mem_insert 0 _
  refine ⟨hbd, le_antisymm (csSup_le ⟨0, hz⟩ hb) ?_⟩
  have hnonneg : 0 ≤ supNorm Ω (ambient Ω f) := le_csSup hbd hz
  apply (BoundedContinuousFunction.norm_le (f := f) hnonneg).2
  intro x
  have hmem : ‖ambient Ω f x.1‖ ∈ normValues Ω (ambient Ω f) :=
    Set.mem_insert_of_mem 0 ⟨x.1, x.2, rfl⟩
  have hle : ‖ambient Ω f x.1‖ ≤ supNorm Ω (ambient Ω f) := le_csSup hbd hmem
  simpa only [ambient_apply f x.2] using hle
/-- Within and ambient first derivatives agree at interior points. -/
theorem dWithin_eq_fderiv {n : ℕ} {Ω : Set (E n)} (hΩ : IsOpen Ω)
    (f : Scalar n) {x : E n} (hx : x ∈ Ω) :
    dWithin Ω f x = fderiv ℝ f x := by
  exact fderivWithin_of_mem_nhds (mem_of_superset (hΩ.mem_nhds hx) subset_closure)
/-- The within Laplacian agrees with the ordinary interior Laplacian. -/
theorem lapWithin_eq_laplacian {n : ℕ} {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) {f : Scalar n}
    (_hf : C2Regular Ω f) {x : E n} (hx : x ∈ Ω) :
    lapWithin Ω f x = Δ f x := by
  have hmem : closure Ω ∈ 𝓝 x :=
    mem_of_superset (hΩ.isOpen.mem_nhds hx) subset_closure
  have he : dWithin Ω f =ᶠ[𝓝 x] fderiv ℝ f := by
    filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
    exact dWithin_eq_fderiv hΩ.isOpen f hy
  have h2 : d2Within Ω f x = fderiv ℝ (fderiv ℝ f) x := by
    unfold d2Within
    rw [fderivWithin_of_mem_nhds hmem]
    exact he.fderiv_eq
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp [lapWithin, h2, basisVector, iteratedFDeriv_two_apply]
/-- Both within derivatives are independent of exterior values. -/
theorem within_jets_congr {n : ℕ} {Ω : Set (E n)} {φ : Scalar n}
    (_hΩ : IsSmoothBoundedDomain Ω φ) {f g : Scalar n}
    (hfg : EqOn f g (closure Ω)) :
    EqOn (dWithin Ω f) (dWithin Ω g) (closure Ω) ∧
      EqOn (d2Within Ω f) (d2Within Ω g) (closure Ω) := by
  have h1 : EqOn (dWithin Ω f) (dWithin Ω g) (closure Ω) := by
    intro x hx
    exact fderivWithin_congr' (𝕜 := ℝ) hfg hx
  refine ⟨h1, ?_⟩
  intro x hx
  exact fderivWithin_congr' (𝕜 := ℝ) h1 hx
end
end Chemotaxis.HigherDim.Existence
end


