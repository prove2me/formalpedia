-- Prove2me | solution 1 for RobustRegulation.nature_lower_corner
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:45:26.798517+00:00
-- url     : https://prove2.me/submissions/cf94487e-addb-40e6-a47a-c58d3658c31f

import Definitions.hex_28.hex_c9.Def_RobustRegulation_Core

set_option autoImplicit false

open MeasureTheory Filter Set
open scoped ENNReal Topology

noncomputable section

-- ===== Env =====
namespace RobustRegulation

namespace TypeEnvironment

variable (E : TypeEnvironment)

lemma Θ_eq : E.Θ = Set.Icc E.lower E.upper := rfl

lemma measurableSet_Θ : MeasurableSet E.Θ := measurableSet_Icc

lemma isCompact_Θ : IsCompact E.Θ := isCompact_Icc

lemma isClosed_Θ : IsClosed E.Θ := isClosed_Icc

lemma convex_Θ : Convex ℝ E.Θ := convex_Icc _ _

instance isProb : IsProbabilityMeasure E.F := E.probability

lemma lower_mem : E.lower ∈ E.Θ := ⟨le_rfl, fun i => (E.nondegenerate i).le⟩

lemma upper_mem : E.upper ∈ E.Θ := ⟨fun i => (E.nondegenerate i).le, le_rfl⟩

lemma F_compl : E.F E.Θᶜ = 0 := by
  obtain ⟨f, hfm, hf0, hfpos, hfout, hF⟩ := E.positive_density
  rw [hF, withDensity_apply_eq_zero' (hfm.ennreal_ofReal.aemeasurable)]
  convert measure_empty (μ := (volume : Measure (TypeVector E.d)))
  ext x
  simp only [mem_inter_iff, mem_setOf_eq, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
  intro h hx
  exact h (by rw [hfout x hx]; simp)

lemma ae_mem : ∀ᵐ θ ∂E.F, θ ∈ E.Θ := by
  rw [ae_iff]; exact E.F_compl

lemma restrict_Θ : E.F.restrict E.Θ = E.F := Measure.restrict_eq_self_of_ae_mem E.ae_mem

lemma F_ac : E.F ≪ volume := by
  obtain ⟨f, hfm, hf0, hfpos, hfout, hF⟩ := E.positive_density
  rw [hF]; exact withDensity_absolutelyContinuous _ _

lemma vol_null_of_F_null (S : Set (TypeVector E.d)) (h : E.F S = 0) :
    volume (E.Θ ∩ S) = 0 := by
  obtain ⟨f, hfm, hf0, hfpos, hfout, hF⟩ := E.positive_density
  rw [hF, withDensity_apply_eq_zero' (hfm.ennreal_ofReal.aemeasurable)] at h
  refine measure_mono_null ?_ h
  intro x ⟨hx, hS⟩
  refine ⟨?_, hS⟩
  simp only [mem_setOf_eq, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  exact hfpos x hx

lemma face_null (i : Fin E.d) (a : ℝ) : E.F {θ | θ i = a} = 0 := by
  apply E.F_ac
  classical
  have hsub : {θ : TypeVector E.d | θ i = a} ⊆
      Set.univ.pi (fun j => if j = i then ({a} : Set ℝ) else Set.univ) := by
    intro θ hθ j _
    by_cases hj : j = i
    · subst hj; simpa using hθ
    · simp [hj]
  refine measure_mono_null hsub ?_
  rw [volume_pi_pi]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp

end TypeEnvironment

/-! ## Basic integrability helpers -/

lemma TypeEnvironment.integrable_of_bdd (E : TypeEnvironment) {φ : TypeVector E.d → ℝ}
    (hφ : AEStronglyMeasurable φ E.F) (K : ℝ) (hK : ∀ θ ∈ E.Θ, |φ θ| ≤ K) :
    Integrable φ E.F :=
  Integrable.of_bound hφ K (E.ae_mem.mono fun θ hθ => by simpa using hK θ hθ)

lemma TypeEnvironment.integrable_mean_mul (E : TypeEnvironment) {μ : ℝ} {m : ConditionalMean E}
    (hm : InMZero E μ m) {φ : TypeVector E.d → ℝ}
    (hφ : AEStronglyMeasurable φ E.F) (K : ℝ) (hK : ∀ θ ∈ E.Θ, |φ θ| ≤ K) :
    Integrable (fun θ => (m θ : ℝ) * φ θ) E.F :=
  hm.2.1.mul_bdd hφ (E.ae_mem.mono fun θ hθ => by simpa using hK θ hθ)

/-- Covariance with a test function splits as `∫ m φ - μ ∫ φ`. -/
lemma TypeEnvironment.cov_eq (E : TypeEnvironment) {μ : ℝ} {m : ConditionalMean E}
    (hm : InMZero E μ m) {φ : TypeVector E.d → ℝ}
    (hφ : AEStronglyMeasurable φ E.F) (K : ℝ) (hK : ∀ θ ∈ E.Θ, |φ θ| ≤ K) :
    SelectionCovariance E μ m φ = ∫ θ, (m θ : ℝ) * φ θ ∂E.F - μ * ∫ θ, φ θ ∂E.F := by
  unfold SelectionCovariance
  simp_rw [sub_mul]
  rw [integral_sub (E.integrable_mean_mul hm hφ K hK) ((E.integrable_of_bdd hφ K hK).const_mul μ),
    integral_const_mul]

/-! ## Contraction maps toward a point of the rectangle -/

def contr {d : ℕ} (a : TypeVector d) (l : ℝ) (y : TypeVector d) : TypeVector d :=
  a + l • (y - a)

lemma contr_continuous {d : ℕ} (a : TypeVector d) (l : ℝ) : Continuous (contr a l) := by
  unfold contr; fun_prop

lemma contr_measurable {d : ℕ} (a : TypeVector d) (l : ℝ) : Measurable (contr a l) :=
  (contr_continuous a l).measurable

lemma contr_mem (E : TypeEnvironment) {a : TypeVector E.d} (ha : a ∈ E.Θ) {l : ℝ}
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) {y : TypeVector E.d} (hy : y ∈ E.Θ) :
    contr a l y ∈ E.Θ := by
  have : contr a l y = (1 - l) • a + l • y := by
    unfold contr; module
  rw [this]
  exact E.convex_Θ ha hy (by linarith) hl0 (by ring)

end RobustRegulation

-- ===== Contr =====
namespace RobustRegulation

/-! ## Contraction maps toward a point of the rectangle -/

lemma contr_ac (E : TypeEnvironment) {a : TypeVector E.d} (ha : a ∈ E.Θ) {l : ℝ}
    (hl0 : 0 < l) (hl1 : l ≤ 1) :
    E.F.map (contr a l) ≪ E.F := by
  refine Measure.AbsolutelyContinuous.mk fun S hS hFS => ?_
  rw [Measure.map_apply (contr_measurable a l) hS]
  have hvol : volume (E.Θ ∩ S) = 0 := E.vol_null_of_F_null S hFS
  have h1 : contr a l ⁻¹' S ∩ E.Θ ⊆ contr a l ⁻¹' (E.Θ ∩ S) := by
    intro y ⟨hyS, hyΘ⟩
    exact ⟨contr_mem E ha hl0.le hl1 hyΘ, hyS⟩
  have h2 : volume (contr a l ⁻¹' (E.Θ ∩ S)) = 0 := by
    have : contr a l ⁻¹' (E.Θ ∩ S) =
        (fun x => l • x) ⁻¹' ((fun z => z + (a - l • a)) ⁻¹' (E.Θ ∩ S)) := by
      ext y; simp only [mem_preimage, contr]
      have : a + l • (y - a) = l • y + (a - l • a) := by module
      rw [this]
    rw [this, Measure.addHaar_preimage_smul _ hl0.ne', measure_preimage_add_right, hvol, mul_zero]
  have h3 : E.F (contr a l ⁻¹' S ∩ E.Θ) = 0 := E.F_ac (measure_mono_null h1 h2)
  have h4 : E.F (contr a l ⁻¹' S ∩ E.Θᶜ) = 0 := measure_mono_null inter_subset_right E.F_compl
  refine measure_mono_null (fun y hy => ?_) (measure_union_null h3 h4)
  by_cases hyΘ : y ∈ E.Θ
  · exact Or.inl ⟨hy, hyΘ⟩
  · exact Or.inr ⟨hy, hyΘ⟩

/-! ## The contraction conditional mean -/

/-- `m = μ · d(T_# F)/dF` for the contraction `T` toward `a` with ratio `l`. -/
def contrMean (E : TypeEnvironment) (μ : ℝ) (a : TypeVector E.d) (l : ℝ) :
    ConditionalMean E :=
  fun θ => Real.toNNReal (μ * ((E.F.map (contr a l)).rnDeriv E.F θ).toReal)

section contrMean

variable (E : TypeEnvironment) {μ : ℝ} (hμ : 0 ≤ μ) {a : TypeVector E.d} (ha : a ∈ E.Θ)
  {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1)
include hμ

lemma contrMean_coe (θ : TypeVector E.d) :
    (contrMean E μ a l θ : ℝ) = μ * ((E.F.map (contr a l)).rnDeriv E.F θ).toReal := by
  unfold contrMean
  rw [Real.coe_toNNReal _ (mul_nonneg hμ ENNReal.toReal_nonneg)]

lemma contrMean_coe_fun :
    (fun θ => (contrMean E μ a l θ : ℝ)) =
      fun θ => μ * ((E.F.map (contr a l)).rnDeriv E.F θ).toReal := by
  funext θ; exact contrMean_coe E hμ θ

lemma contrMean_measurable : Measurable (fun θ => (contrMean E μ a l θ : ℝ)) := by
  rw [contrMean_coe_fun E hμ]
  exact (Measure.measurable_rnDeriv _ _).ennreal_toReal.const_mul μ

lemma contrMean_integrable : Integrable (fun θ => (contrMean E μ a l θ : ℝ)) E.F := by
  rw [contrMean_coe_fun E hμ]
  exact Measure.integrable_toReal_rnDeriv.const_mul μ

include ha hl0 hl1

lemma contrMean_integral_mul (φ : TypeVector E.d → ℝ) (hφ : AEStronglyMeasurable φ E.F) :
    ∫ θ, (contrMean E μ a l θ : ℝ) * φ θ ∂E.F = μ * ∫ θ, φ (contr a l θ) ∂E.F := by
  have hac := contr_ac E ha hl0 hl1
  have : IsProbabilityMeasure (E.F.map (contr a l)) :=
    Measure.isProbabilityMeasure_map (contr_measurable a l).aemeasurable
  simp_rw [contrMean_coe E hμ, mul_assoc]
  rw [integral_const_mul]
  congr 1
  have : SigmaFinite E.F := inferInstance
  have : SigmaFinite (E.F.map (contr a l)) := inferInstance
  have := integral_rnDeriv_smul (μ := E.F.map (contr a l)) (ν := E.F) (f := φ) hac
  simp only [smul_eq_mul] at this
  rw [this, integral_map (contr_measurable a l).aemeasurable (hφ.mono_ac hac)]

lemma contrMean_inMZero : InMZero E μ (contrMean E μ a l) := by
  refine ⟨contrMean_measurable E hμ, contrMean_integrable E hμ, ?_⟩
  have := contrMean_integral_mul E hμ ha hl0 hl1 (fun _ => (1 : ℝ)) aestronglyMeasurable_const
  simp only [mul_one, integral_const, smul_eq_mul] at this
  rw [this]; simp

end contrMean

lemma contr_lower_le (E : TypeEnvironment) {l : ℝ} (hl1 : l ≤ 1) (y : TypeVector E.d)
    (hy : y ∈ E.Θ) : contr E.lower l y ≤ y := by
  intro i
  simp only [contr, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have := hy.1 i
  nlinarith

lemma le_contr_upper (E : TypeEnvironment) {l : ℝ} (hl1 : l ≤ 1) (y : TypeVector E.d)
    (hy : y ∈ E.Θ) : y ≤ contr E.upper l y := by
  intro i
  simp only [contr, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have := hy.2 i
  nlinarith

section contrSel

variable (E : TypeEnvironment) {μ : ℝ} (hμ : 0 ≤ μ) {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1)
include hμ hl0 hl1

lemma contrMean_cov (a : TypeVector E.d) (ha : a ∈ E.Θ) (φ : TypeVector E.d → ℝ)
    (hφm : Measurable φ) (hφb : E.Bounded φ) :
    SelectionCovariance E μ (contrMean E μ a l) φ =
      μ * (∫ θ, φ (contr a l θ) ∂E.F - ∫ θ, φ θ ∂E.F) := by
  obtain ⟨K, -, hK⟩ := hφb
  rw [E.cov_eq (contrMean_inMZero E hμ ha hl0 hl1) hφm.aestronglyMeasurable K hK,
    contrMean_integral_mul E hμ ha hl0 hl1 φ hφm.aestronglyMeasurable, mul_sub]

lemma contrMean_lower_negative :
    InSelectionSet E μ .negative (contrMean E μ E.lower l) := by
  refine ⟨contrMean_inMZero E hμ E.lower_mem hl0 hl1, ?_⟩
  intro φ hφm hφb hφmono
  rw [contrMean_cov E hμ hl0 hl1 E.lower E.lower_mem φ hφm hφb]
  apply mul_nonpos_of_nonneg_of_nonpos hμ
  rw [sub_nonpos]
  obtain ⟨K, -, hK⟩ := hφb
  have hcm : Measurable (fun θ => φ (contr E.lower l θ)) := hφm.comp (contr_measurable _ _)
  refine integral_mono_ae
    (E.integrable_of_bdd hcm.aestronglyMeasurable K
      (fun θ hθ => hK _ (contr_mem E E.lower_mem hl0.le hl1 hθ)))
    (E.integrable_of_bdd hφm.aestronglyMeasurable K hK) ?_
  filter_upwards [E.ae_mem] with θ hθ
  exact hφmono (contr_mem E E.lower_mem hl0.le hl1 hθ) hθ (contr_lower_le E hl1 θ hθ)

lemma contrMean_upper_positive :
    InSelectionSet E μ .positive (contrMean E μ E.upper l) := by
  refine ⟨contrMean_inMZero E hμ E.upper_mem hl0 hl1, ?_⟩
  intro φ hφm hφb hφmono
  rw [contrMean_cov E hμ hl0 hl1 E.upper E.upper_mem φ hφm hφb]
  apply mul_nonneg hμ
  rw [sub_nonneg]
  obtain ⟨K, -, hK⟩ := hφb
  have hcm : Measurable (fun θ => φ (contr E.upper l θ)) := hφm.comp (contr_measurable _ _)
  refine integral_mono_ae
    (E.integrable_of_bdd hφm.aestronglyMeasurable K hK)
    (E.integrable_of_bdd hcm.aestronglyMeasurable K
      (fun θ hθ => hK _ (contr_mem E E.upper_mem hl0.le hl1 hθ))) ?_
  filter_upwards [E.ae_mem] with θ hθ
  exact hφmono hθ (contr_mem E E.upper_mem hl0.le hl1 hθ) (le_contr_upper E hl1 θ hθ)

end contrSel

end RobustRegulation

open RobustRegulation in
theorem solution (E : TypeEnvironment) (μ : ℝ) (hμ : 0 ≤ μ) (l : ℝ) (hl0 : 0 < l)
    (hl1 : l ≤ 1) :
    ∃ m : ConditionalMean E, InSelectionSet E μ .negative m ∧
      ∀ φ : TypeVector E.d → ℝ, AEStronglyMeasurable φ E.F →
        AEStronglyMeasurable (fun θ => φ (E.lower + l • (θ - E.lower))) E.F ∧
        ∫ θ, (m θ : ℝ) * φ θ ∂E.F = μ * ∫ θ, φ (E.lower + l • (θ - E.lower)) ∂E.F :=
  ⟨contrMean E μ E.lower l, contrMean_lower_negative E hμ hl0 hl1,
    fun φ hφ => ⟨(hφ.mono_ac (contr_ac E E.lower_mem hl0 hl1)).comp_aemeasurable
      (contr_measurable _ _).aemeasurable, contrMean_integral_mul E hμ E.lower_mem hl0 hl1 φ hφ⟩⟩
