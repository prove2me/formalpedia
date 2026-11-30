-- Prove2me | Definitions.hex_90.hex_02.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_IsHilbertSchmidtOfAeEqDual
-- name    : GroundTheory_AutomorphicForms_CuspidalDiscreteness_IsHilbertSchmidtOfAeEqDual
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T09:49:02.549205+00:00
-- url     : https://prove2.me/theorems/9002443c-c116-53f4-9e96-a497fb8604e1
-- title:
--   Is Hilbert Schmidt Of Ae Eq Dual
-- statement:
--   Definitions and structural lemmas for Is Hilbert Schmidt Of Ae Eq Dual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/IsHilbertSchmidtOfAeEqDual.lean

import Mathlib
import Definitions.hex_b6.hex_a5.Def_GroundTheory_AutomorphicForms_QuotientKernel
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Theorems.hex_9e.hex_7a.Thm_GroundTheory_Automorphic_RightCosetSpace_finite_setOf_mem_of_isCompact
import Theorems.hex_ba.hex_95.Thm_GroundTheory_Automorphic_RightCosetSpace_lintegral_eq_lintegral_automorphize
import Theorems.hex_82.hex_b6.Thm_GroundTheory_Automorphic_RightCosetSpace_mk_mul_of_mem
import Theorems.hex_a1.hex_00.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernelC_apply
import Theorems.hex_e8.hex_2a.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernel_mk
import Theorems.hex_da.hex_3b.Thm_GroundTheory_Automorphic_RightCosetSpace_rightRegular_apply
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_72.hex_ec.Thm_GroundTheory_Automorphic_UnitaryRep_directSum_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.quotientKernelC_apply
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.quotientKernel_mk
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.rightRegular_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.directSum_apply


set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open scoped ENNReal Pointwise InnerProductSpace ComplexConjugate
namespace GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
section HilbertSchmidt
variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
end HilbertSchmidt
theorem norm_le_of_enorm_sq_le {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {z : E} {v : F} {A : ℝ≥0∞} (hA : A ≠ ⊤) (h : ‖z‖ₑ ^ 2 ≤ A * ‖v‖ₑ ^ 2) :
    ‖z‖ ≤ √A.toReal * ‖v‖ := by
  have h' : ‖z‖ ^ 2 ≤ A.toReal * ‖v‖ ^ 2 := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top hA (by simp)) h
    simpa [ENNReal.toReal_mul, ENNReal.toReal_pow, toReal_enorm] using this
  rw [← Real.sqrt_sq (norm_nonneg z), ← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul
    ENNReal.toReal_nonneg]
  exact Real.sqrt_le_sqrt h'
namespace RightCosetSpace
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ]
omit [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in

theorem exists_encard_le_of_isCompact {C : Set G} (hC : IsCompact C) :
    ∃ N : ℕ, ∀ g : G, {γ : Γ | γ • g ∈ C}.encard ≤ N := by
  have hfin := finite_setOf_mem_of_isCompact Γ (hC.mul hC.inv)
  refine ⟨hfin.toFinset.card, fun g => ?_⟩
  rcases eq_empty_or_nonempty {γ : Γ | γ • g ∈ C} with h | ⟨γ₀, hγ₀⟩
  · rw [h, encard_empty]; simp
  have hsub : (fun γ : Γ => γ * γ₀⁻¹) '' {γ : Γ | γ • g ∈ C} ⊆ {δ : Γ | (δ : G) ∈ C * C⁻¹} := by
    rintro _ ⟨γ, hγ, rfl⟩
    refine ⟨γ • g, hγ, (γ₀ • g)⁻¹, Set.inv_mem_inv.2 hγ₀, ?_⟩
    simp only [Subgroup.smul_def, smul_eq_mul, mul_inv_rev, Subgroup.coe_mul, Subgroup.coe_inv]
    group
  calc {γ : Γ | γ • g ∈ C}.encard
      = ((fun γ : Γ => γ * γ₀⁻¹) '' {γ : Γ | γ • g ∈ C}).encard :=
        ((mul_left_injective γ₀⁻¹).injOn).encard_image.symm
    _ ≤ {δ : Γ | (δ : G) ∈ C * C⁻¹}.encard := encard_le_encard hsub
    _ = hfin.toFinset.card := hfin.encard_eq_coe_toFinset_card
variable (μ : Measure G) [μ.IsMulLeftInvariant]
theorem lintegral_indicator_le {E : Set G} (hE : MeasurableSet E) {N : ℕ}
    (hN : ∀ g : G, {γ : Γ | γ • g ∈ E}.encard ≤ N) {h : RightCosetSpace Γ → ℝ≥0∞}
    (hh : Measurable h) :
    ∫⁻ g in E, h (mk Γ g) ∂μ ≤ N * ∫⁻ x, h x ∂quotientMeasure Γ μ := by
  rw [← lintegral_indicator hE, lintegral_eq_lintegral_automorphize (Γ := Γ) μ
    (f := E.indicator fun g => h (mk Γ g)) ((hh.comp (measurable_mk Γ)).indicator hE).aemeasurable,
    ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top N)]
  refine lintegral_mono fun x => ?_
  obtain ⟨g, rfl⟩ := mk_surjective Γ x
  change ∑' γ : Γ, E.indicator (fun g => h (mk Γ g)) (γ • g) ≤ N * h (mk Γ g)
  have hrw : ∀ γ : Γ, E.indicator (fun g => h (mk Γ g)) (γ • g) =
      {γ : Γ | γ • g ∈ E}.indicator (fun _ => h (mk Γ g)) γ := by
    intro γ
    by_cases hγ : γ • g ∈ E
    · rw [indicator_of_mem hγ, indicator_of_mem (show γ ∈ {γ : Γ | γ • g ∈ E} from hγ), mk_smul]
    · rw [indicator_of_notMem hγ, indicator_of_notMem (show γ ∉ {γ : Γ | γ • g ∈ E} from hγ)]
  simp_rw [hrw]
  rw [← tsum_subtype, ENNReal.tsum_set_const]
  gcongr
  have := hN g
  exact_mod_cast this
theorem quasiMeasurePreserving_mk :
    Measure.QuasiMeasurePreserving (mk Γ) μ (quotientMeasure Γ μ) := by
  refine ⟨measurable_mk Γ, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  rw [Measure.map_apply (measurable_mk Γ) hs]
  have hs' : MeasurableSet (mk Γ ⁻¹' s) := hs.preimage (measurable_mk Γ)
  rw [← lintegral_indicator_one hs', lintegral_eq_lintegral_automorphize (Γ := Γ) μ
    (f := (mk Γ ⁻¹' s).indicator 1) (measurable_one.indicator hs').aemeasurable]
  refine nonpos_iff_eq_zero.1 ?_
  calc ∫⁻ x, MulAction.automorphize ((mk Γ ⁻¹' s).indicator 1) x ∂quotientMeasure Γ μ
      ≤ ∫⁻ x, s.indicator (fun _ => ⊤) x ∂quotientMeasure Γ μ := by
        refine lintegral_mono fun x => ?_
        obtain ⟨g, rfl⟩ := mk_surjective Γ x
        by_cases hx : mk Γ g ∈ s
        · rw [indicator_of_mem hx]; exact le_top
        · change ∑' γ : Γ, (mk Γ ⁻¹' s).indicator 1 (γ • g) ≤ _
          have : ∀ γ : Γ, (mk Γ ⁻¹' s).indicator (1 : G → ℝ≥0∞) (γ • g) = 0 := fun γ =>
            indicator_of_notMem (by simpa [mk_smul] using hx) _
          simp [this]
    _ = 0 := by rw [lintegral_indicator_const hs, h0, mul_zero]
theorem stronglyMeasurable_lift (φ : Lp ℂ 2 (quotientMeasure Γ μ)) :
    StronglyMeasurable fun g => φ (mk Γ g) :=
  (Lp.stronglyMeasurable φ).comp_measurable (measurable_mk Γ)
theorem lintegral_lift_sq_le (φ : Lp ℂ 2 (quotientMeasure Γ μ)) {E : Set G} (hE : MeasurableSet E)
    {N : ℕ} (hN : ∀ g : G, {γ : Γ | γ • g ∈ E}.encard ≤ N) :
    ∫⁻ g in E, ‖φ (mk Γ g)‖ₑ ^ 2 ∂μ ≤ N * ‖φ‖ₑ ^ 2 := by
  rw [Lp.enorm_def, L2Kernel.eLpNorm_two_sq]
  exact lintegral_indicator_le Γ μ hE hN
    ((Lp.stronglyMeasurable φ).measurable.enorm.pow_const 2)
theorem lintegral_lift_sq_lt_top (φ : Lp ℂ 2 (quotientMeasure Γ μ)) {C : Set G} (hC : IsCompact C) :
    ∫⁻ g in C, ‖φ (mk Γ g)‖ₑ ^ 2 ∂μ < ⊤ := by
  obtain ⟨N, hN⟩ := exists_encard_le_of_isCompact Γ hC
  refine (lintegral_lift_sq_le Γ μ φ hC.measurableSet hN).trans_lt ?_
  exact ENNReal.mul_lt_top (by simp) (ENNReal.pow_lt_top enorm_lt_top)
variable [IsFiniteMeasureOnCompacts μ]
theorem integrableOn_lift (φ : Lp ℂ 2 (quotientMeasure Γ μ)) {C : Set G} (hC : IsCompact C) :
    IntegrableOn (fun g => φ (mk Γ g)) C μ := by
  have hm : MemLp (fun g => φ (mk Γ g)) 2 (μ.restrict C) := by
    refine ⟨(stronglyMeasurable_lift Γ μ φ).aestronglyMeasurable, ?_⟩
    refine L2Kernel.lt_top_of_sq_lt_top ?_
    rw [L2Kernel.eLpNorm_two_sq]
    exact lintegral_lift_sq_lt_top Γ μ φ hC
  have : IsFiniteMeasure (μ.restrict C) := ⟨by rw [Measure.restrict_apply_univ]; exact hC.measure_lt_top⟩
  exact hm.integrable one_le_two
def rconv (f : G → ℂ) (φ : Lp ℂ 2 (quotientMeasure Γ μ)) (x : G) : ℂ :=
  ∫ y, f (x⁻¹ * y) * φ (mk Γ y) ∂μ
theorem integrable_rconv (f : CompactlySupportedContinuousMap G ℂ)
    (φ : Lp ℂ 2 (quotientMeasure Γ μ)) (x : G) :
    Integrable (fun y => f (x⁻¹ * y) * φ (mk Γ y)) μ := by
  have hC : IsCompact ((x * ·) '' tsupport (f : G → ℂ)) :=
    f.hasCompactSupport.isCompact.image (continuous_const_mul x)
  have hzero : ∀ y ∉ (x * ·) '' tsupport (f : G → ℂ), f (x⁻¹ * y) * φ (mk Γ y) = 0 := by
    intro y hy
    have : x⁻¹ * y ∉ tsupport (f : G → ℂ) := fun h => hy ⟨x⁻¹ * y, h, by simp⟩
    simp [image_eq_zero_of_notMem_tsupport this]
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero ?_ hzero
  obtain ⟨M, hM⟩ := f.continuous.bounded_above_of_compact_support f.hasCompactSupport
  exact (integrableOn_lift Γ μ φ hC).bdd_mul
    (f.continuous.comp (continuous_const_mul x⁻¹)).aestronglyMeasurable
    (Eventually.of_forall fun y => hM _)
theorem rconv_mul_left (f : G → ℂ) (φ : Lp ℂ 2 (quotientMeasure Γ μ)) {γ : G} (hγ : γ ∈ Γ)
    (x : G) : rconv Γ μ f φ (γ * x) = rconv Γ μ f φ x := by
  unfold rconv
  rw [← integral_mul_left_eq_self (fun y => f ((γ * x)⁻¹ * y) * φ (mk Γ y)) γ]
  congr 1
  ext y
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left, mk_mul_of_mem hγ]
theorem rconv_add (f : CompactlySupportedContinuousMap G ℂ) (φ ψ : Lp ℂ 2 (quotientMeasure Γ μ))
    (x : G) : rconv Γ μ f (φ + ψ) x = rconv Γ μ f φ x + rconv Γ μ f ψ x := by
  unfold rconv
  rw [← integral_add (integrable_rconv Γ μ f φ x) (integrable_rconv Γ μ f ψ x)]
  refine integral_congr_ae ?_
  filter_upwards [(quasiMeasurePreserving_mk Γ μ).ae_eq_comp (Lp.coeFn_add φ ψ)] with y hy
  simp only [comp_apply, Pi.add_apply] at hy
  rw [hy, mul_add]
theorem rconv_smul (f : CompactlySupportedContinuousMap G ℂ) (c : ℂ)
    (φ : Lp ℂ 2 (quotientMeasure Γ μ)) (x : G) :
    rconv Γ μ f (c • φ) x = c * rconv Γ μ f φ x := by
  unfold rconv
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [(quasiMeasurePreserving_mk Γ μ).ae_eq_comp (Lp.coeFn_smul c φ)] with y hy
  simp only [comp_apply, Pi.smul_apply, smul_eq_mul] at hy
  rw [hy]
  ring
theorem enorm_rconv_sq_le (f : CompactlySupportedContinuousMap G ℂ)
    (φ : Lp ℂ 2 (quotientMeasure Γ μ)) (x : G) {S : Set G} (hS : MeasurableSet S)
    (hfS : ∀ y ∉ S, f (x⁻¹ * y) = 0) {N : ℕ} (hN : ∀ g : G, {γ : Γ | γ • g ∈ S}.encard ≤ N) :
    ‖rconv Γ μ f φ x‖ₑ ^ 2 ≤ (∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ) * (N * ‖φ‖ₑ ^ 2) := by
  have hm1 : AEMeasurable (fun y => ‖f (x⁻¹ * y)‖ₑ) μ :=
    (f.continuous.comp (continuous_const_mul x⁻¹)).measurable.enorm.aemeasurable
  have hm2 : AEMeasurable (S.indicator fun y => ‖φ (mk Γ y)‖ₑ) μ :=
    ((stronglyMeasurable_lift Γ μ φ).measurable.enorm.indicator hS).aemeasurable
  calc ‖rconv Γ μ f φ x‖ₑ ^ 2
      ≤ (∫⁻ y, ‖f (x⁻¹ * y)‖ₑ * S.indicator (fun y => ‖φ (mk Γ y)‖ₑ) y ∂μ) ^ 2 := by
        gcongr
        refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
        congr 1
        ext y
        by_cases hy : y ∈ S
        · rw [indicator_of_mem hy, enorm_mul]
        · rw [indicator_of_notMem hy, hfS y hy]
          simp
    _ ≤ (∫⁻ y, ‖f (x⁻¹ * y)‖ₑ ^ 2 ∂μ) *
          ∫⁻ y, S.indicator (fun y => ‖φ (mk Γ y)‖ₑ) y ^ 2 ∂μ :=
        L2Kernel.lintegral_mul_sq_le μ hm1 hm2
    _ = (∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ) * ∫⁻ y in S, ‖φ (mk Γ y)‖ₑ ^ 2 ∂μ := by
        congr 1
        · exact lintegral_mul_left_eq_self (fun y => ‖f y‖ₑ ^ 2) x⁻¹
        · rw [← lintegral_indicator hS]
          congr 1
          ext y
          by_cases hy : y ∈ S
          · simp [hy]
          · simp [hy]
    _ ≤ _ := by
        gcongr
        exact lintegral_lift_sq_le Γ μ φ hS hN
theorem exists_norm_rconv_le (f : CompactlySupportedContinuousMap G ℂ) (x : G) :
    ∃ C : ℝ, ∀ φ : Lp ℂ 2 (quotientMeasure Γ μ), ‖rconv Γ μ f φ x‖ ≤ C * ‖φ‖ := by
  have hC : IsCompact ((x * ·) '' tsupport (f : G → ℂ)) :=
    f.hasCompactSupport.isCompact.image (continuous_const_mul x)
  obtain ⟨N, hN⟩ := exists_encard_le_of_isCompact Γ hC
  have hf2 : ∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ ≠ ⊤ := by
    have := (f.continuous.memLp_of_hasCompactSupport (μ := μ) (p := 2) f.hasCompactSupport).2
    rw [← L2Kernel.eLpNorm_two_sq]
    exact (ENNReal.pow_lt_top this).ne
  refine ⟨√((∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ) * N).toReal, fun φ => ?_⟩
  refine norm_le_of_enorm_sq_le (ENNReal.mul_ne_top hf2 (by simp)) ?_
  rw [mul_assoc]
  refine enorm_rconv_sq_le Γ μ f φ x hC.measurableSet (fun y hy => ?_) hN
  have : x⁻¹ * y ∉ tsupport (f : G → ℂ) := fun h => hy ⟨x⁻¹ * y, h, by simp⟩
  exact image_eq_zero_of_notMem_tsupport this
def rconvCLM (f : CompactlySupportedContinuousMap G ℂ) (x : G) :
    StrongDual ℂ (Lp ℂ 2 (quotientMeasure Γ μ)) :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun φ => rconv Γ μ f φ x
      map_add' := fun φ ψ => rconv_add Γ μ f φ ψ x
      map_smul' := fun c φ => rconv_smul Γ μ f c φ x }
    (exists_norm_rconv_le Γ μ f x)
def rconvQ (f : CompactlySupportedContinuousMap G ℂ) (φ : Lp ℂ 2 (quotientMeasure Γ μ)) :
    RightCosetSpace Γ → ℂ :=
  Quotient.lift (rconv Γ μ f φ) fun a b hab => by
    obtain ⟨γ, rfl⟩ := hab
    exact rconv_mul_left Γ μ f φ γ.2 b
section Operator
variable [μ.IsMulRightInvariant] [IsFiniteMeasure (quotientMeasure Γ μ)]
end Operator
end RightCosetSpace
end
end GroundTheory.Automorphic


