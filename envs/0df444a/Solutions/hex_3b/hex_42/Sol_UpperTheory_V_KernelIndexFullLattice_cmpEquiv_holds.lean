-- Prove2me | solution 1 for UpperTheory.V.KernelIndexFullLattice.cmpEquiv_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:53:06.103653+00:00
-- url     : https://prove2.me/submissions/03993321-4962-4b50-a5fe-cb1c7c2367f0

import Definitions.hex_d8.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_AbsCompactAlt
import Definitions.hex_22.hex_34.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_LiftCmp
import Definitions.hex_72.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_CmpEquiv
import Theorems.hex_65.hex_48.Thm_GlobalTheory_AutMult_IsIsotypicAlg_refl
import Theorems.hex_54.hex_6c.Thm_GlobalTheory_CuspMult_IsFinIso_refl
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_4d.hex_ce.Thm_GroundTheory_Automorphic_CuspidalSpectrum_retractOne_mul
import Theorems.hex_f7.hex_35.Thm_GroundTheory_Automorphic_RightCosetSpace_coeFn_rightTranslate
import Theorems.hex_20.hex_87.Thm_GroundTheory_Automorphic_Spherical_DomLE_refl
import Theorems.hex_3d.hex_41.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_refl
import Theorems.hex_92.hex_05.Thm_UpperTheory_V_KernelIndexFullLattice_liftCmp_holds
import Mathlib
import Definitions.hex_61.hex_5d.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsContRep
import Definitions.hex_19.hex_e9.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_FixedOpen
import Definitions.hex_bb.hex_6e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsIsOpenForallCuspRepTFinOneEq

/- Private copy of GroundTheory.Automorphic.CuspidalSpectrum.toLp_cuspRepT with its own proof. -/
section
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open scoped InnerProductSpace
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm RightCosetSpace Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => Reduction.rationalGLOne K n
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.CuspidalSpectrum
private theorem _root_.GroundTheory.Automorphic.CuspidalSpectrum.toLp_cuspRepT (g : normOneGL K n) (v : CuspL2 μ) :
    toLp μ (cuspRepT μ g v) = rightRegularRep Γ₁ μ g (toLp μ v) := rfl
end GroundTheory.Automorphic.CuspidalSpectrum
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
open MeasureTheory GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.UnitaryBC GlobalTheory.DiscSpec
open GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
namespace UpperTheory.V.KernelIndexFullLattice
theorem _root_.solution :
    UpperTheory.V.KernelIndexFullLattice.CmpEquiv := by
  intro E _ _ _ a μ _ _ μ₁ _ hp g v
  rw [l2DiscreteQuotient_ext_iff_lift_ae_eq]
  have h1 := UpperTheory.V.KernelIndexFullLattice.liftCmp_holds E a μ μ₁ hp v _ (Filter.EventuallyEq.refl _ _)
  have h2 := (MeasureTheory.measurePreserving_mul_right μ g).quasiMeasurePreserving.ae h1
  have h3 : (toLp μ₁ (cuspRepT μ₁ (retractOne g) v) : RightCosetSpace (UpperTheory.V.KernelIndexFullLattice.Γ1 E a) → ℂ)
      =ᵐ[RightCosetSpace.quotientMeasure (UpperTheory.V.KernelIndexFullLattice.Γ1 E a) μ₁] fun x =>
        (toLp μ₁ v : RightCosetSpace (UpperTheory.V.KernelIndexFullLattice.Γ1 E a) → ℂ)
          (RightCosetSpace.rightMul (UpperTheory.V.KernelIndexFullLattice.Γ1 E a) (retractOne g) x) := by
    rw [toLp_cuspRepT]
    exact RightCosetSpace.coeFn_rightTranslate _ μ₁ (retractOne g) (toLp μ₁ v)
  have h4 := UpperTheory.V.KernelIndexFullLattice.liftCmp_holds E a μ μ₁ hp _ _ h3
  filter_upwards [lift_R g (UpperTheory.V.KernelIndexFullLattice.cmp hp v), h2, h4] with x hx1 hx2 hx4
  rw [hx1, hx4, hx2, RightCosetSpace.rightMul_mk, retractOne_mul]
end UpperTheory.V.KernelIndexFullLattice
