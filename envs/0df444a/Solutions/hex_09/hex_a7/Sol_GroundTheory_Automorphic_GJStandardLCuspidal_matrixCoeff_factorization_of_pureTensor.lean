-- Prove2me | solution 1 for GroundTheory.Automorphic.GJStandardLCuspidal.matrixCoeff_factorization_of_pureTensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T01:34:29.306168+00:00
-- url     : https://prove2.me/submissions/a7e602a3-fd73-4407-9ba5-ad1941031de7

import Mathlib
import Definitions.hex_4a.hex_ee.Def_GroundTheory_AutomorphicForms_GL2_GJStandardL
import Definitions.hex_52.hex_48.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CuspidalRepBasic
import Definitions.hex_f2.hex_d5.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeSatakeRep
import Definitions.hex_d1.hex_0b.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLCuspidalGen
import Theorems.hex_fa.hex_53.Thm_GroundTheory_Automorphic_GJStandardLCuspidal_abstract_form
import Theorems.hex_41.hex_e1.Thm_GroundTheory_Automorphic_GJStandardLCuspidal_phi_ne
import Theorems.hex_fe.hex_c1.Thm_GroundTheory_Automorphic_GJStandardLCuspidal_central0
import Theorems.hex_d4.hex_34.Thm_GroundTheory_Automorphic_GJStandardLCuspidal_Bv_inv
import Theorems.hex_9b.hex_d9.Thm_GroundTheory_Automorphic_GJStandardLCuspidal_Bv_self
import Theorems.hex_da.hex_7b.Thm_GroundTheory_Automorphic_GJStandardLCuspidal_Fc_one
import Theorems.hex_4b.hex_2a.Thm_GroundTheory_Automorphic_GJStandardLCuspidal_Fc_Ev
import Theorems.hex_b6.hex_1e.Thm_GroundTheory_Automorphic_GJStandardLCuspidal_coeff_factor
import Theorems.hex_e6.hex_0b.Thm_GroundTheory_Automorphic_AutomorphicForm_CuspidalAutomorphicRepresentation_ext
import Theorems.hex_87.hex_2d.Thm_GroundTheory_Automorphic_AutomorphicForm_CuspidalAutomorphicRepresentation_isAdmissible
import Theorems.hex_5c.hex_9f.Thm_GroundTheory_Automorphic_GJStandardL_eventually_localComp_mem
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_28.hex_6b.Thm_GroundTheory_Automorphic_mem_fixedVectors
import Theorems.hex_4e.hex_72.Thm_GroundTheory_Automorphic_mem_smoothVectors_iff
import Theorems.hex_38.hex_13.Thm_GroundTheory_Global_RayClassGroup_finite
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Definitions.hex_ed.hex_bf.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_NonemptyAdelicDecomposition
import Definitions.hex_d1.hex_25.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDecay
import Definitions.hex_b4.hex_b2.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsMeasure
import Definitions.hex_52.hex_e7.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CentralCusp
import Theorems.hex_01.hex_00.Thm_GroundTheory_Automorphic_CuspidalSpectrum_injOn_cuspToL2

/- Private copy of GroundTheory.Automorphic.AutomorphicForm.eq_zero_of_petersson_inner_self_eq_zero with its own proof. -/
section
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.AutomorphicForm
open NumberField MeasureTheory Filter Topology CuspidalSpectrum RightCosetSpace
set_option linter.unusedSectionVars false
attribute [local instance 100] LieRing.ofAssociativeRing
variable (K : Type*) [Field K] [NumberField K] (n : ℕ)
variable {K n}
variable (μ : Measure (Reduction.normOneGL K n)) [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.AutomorphicForm
private theorem _root_.GroundTheory.Automorphic.AutomorphicForm.eq_zero_of_petersson_inner_self_eq_zero {φ : cuspForms K n} (hφ : φ ∈ centralCuspForms K n)
    (h : inner ℂ (cuspToL2 μ φ) (cuspToL2 μ φ) = 0) : φ = 0 := by
  have h0 : cuspToL2 μ φ = 0 := inner_self_eq_zero.1 h
  exact injOn_cuspToL2 μ (hφ : _) (fun s x => rfl) (h0.trans (map_zero (cuspToL2 μ)).symm)
end GroundTheory.Automorphic.AutomorphicForm
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.HeckeAlgebra
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJStandardLCuspidal
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
open AutomorphicForm CuspidalSpectrum AdelicGLn GLnLocal RestrictedTensor
open scoped TensorProduct Classical
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
open scoped Classical
namespace GroundTheory.Automorphic.GJStandardLCuspidal
theorem _root_.solution (P : CuspidalAutomorphicRepresentation K n) (D : AdelicDecomposition P.toModule)
    (μ : Measure (Reduction.normOneGL K n)) [μ.IsHaarMeasure] (a : D.toDecomposition.W₁)
    (x : ∀ v, D.finite.W v) (hx : IsRestricted D.finite.ξ x) (ha : a ≠ 0) (hx0 : ∀ v, x v ≠ 0) :
    ∃ (ℓ : ∀ v, Module.Dual ℂ (D.finite.W v)) (fi : InfiniteAdelicGL K n → ℂ),
      (∀ v, ℓ v ∈ smoothVectors (Representation.dual (D.finite.π v))) ∧ (∀ v, ℓ v (x v) = 1) ∧
      (∀ v, x v ∈ fixedVectors (D.finite.π v) (integralGL (v.adicCompletion K) n) →
        ℓ v ∈ fixedVectors (Representation.dual (D.finite.π v)) (integralGL (v.adicCompletion K) n)) ∧
      (∀ g, Fc P D a x hx μ g = fi (GJStandardL.archComp K n g) *
        ∏ᶠ v : HeightOneSpectrum (𝓞 K), Parabolic.matrixCoeff (F := v.adicCompletion K) (D.finite.π v) (x v) (ℓ v)
          (GJStandardL.localComp n v g)) ∧
      Fc P D a x hx μ 1 ≠ 0 := by
  have hφ0 : Phi0 P D a x hx ≠ 0 := fun h => phi_ne D a x hx ha hx0 (Subtype.ext h)
  have hF1 : Fc P D a x hx μ 1 ≠ 0 := fun h => hφ0 (eq_zero_of_petersson_inner_self_eq_zero μ
    (central0 P D a x hx) ((Fc_one P D a x hx μ).symm.trans h))
  have hl := fun v => abstract_form (Bv P D a x hx μ v) (Bv_inv P D a x hx μ v) (x v)
    (Fc P D a x hx μ 1)
    ((congrArg₂ (inner ℂ) (Bv_self P D a x hx μ v) (Bv_self P D a x hx μ v)).trans
      (Fc_one P D a x hx μ).symm) hF1
  choose ℓ hℓ hℓ1 hℓ2 using hl
  have hS : ∀ᶠ v in cofinite, x v ∈ fixedVectors (D.finite.π v) (integralGL (v.adicCompletion K) n) := by
    filter_upwards [hx, D.finite.mem_fixedVectors] with v h1 h2
    rw [h1]
    exact h2
  refine ⟨ℓ, fun y => Fc P D a x hx μ ((prodEquiv K n).symm (y, 1)), fun v => ?_, hℓ1,
    fun v hv => hℓ v _ hv, fun g => ?_, hF1⟩
  · obtain ⟨K', -, hKo, hKx⟩ := (mem_smoothVectors_iff _).1
      (show x v ∈ smoothVectors (D.finite.π v) from (D.finite.isAdmissible v).1 (x v))
    exact smooth_of_mem_fixedVectors hKo (hℓ v K' hKx)
  · have hT : ∀ᶠ v in cofinite, D.finite.π v (GJStandardL.localComp n v g) (x v) = x v := by
      filter_upwards [hS, GJStandardL.eventually_localComp_mem g] with v h1 h2
      exact h1 _ h2
    have hT' := Filter.eventually_cofinite.1 hT
    have hfac := coeff_factor P D a x hx μ (fun v y => ℓ v (D.finite.π v y (x v)))
      (fun v y => (hℓ2 v _).trans (Fc_Ev P D a x hx μ v y).symm) ha hx0 hF1 hT'.toFinset g
      (fun v hv => by
        by_contra h
        exact hv (hT'.mem_toFinset.2 h))
    refine hfac.trans (congrArg _ ?_)
    refine (finprod_eq_prod_of_mulSupport_subset _ ?_).symm
    intro v hv
    by_contra hvT
    apply hv
    have hk : D.finite.π v (GJStandardL.localComp n v g) (x v) = x v := by
      by_contra h
      exact hvT (hT'.mem_toFinset.2 h)
    show ℓ v (D.finite.π v (GJStandardL.localComp n v g) (x v)) = 1
    rw [hk, hℓ1 v]
end GroundTheory.Automorphic.GJStandardLCuspidal
