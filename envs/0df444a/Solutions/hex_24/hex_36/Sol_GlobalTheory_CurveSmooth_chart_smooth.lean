-- Prove2me | solution 1 for GlobalTheory.CurveSmooth.chart_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T19:00:51.345943+00:00
-- url     : https://prove2.me/submissions/79ed7b3e-0ca7-420e-845e-de95e3102183

import Mathlib
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_17.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeometricallyConnectedOfAlgClosedInFunctionField
import Definitions.hex_9a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopologicalKrullDimEqSucc
import Definitions.hex_9a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLocalSubringGenericPoint
import Definitions.hex_b7.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartSmooth
import Theorems.hex_94.hex_ec.Thm_GlobalTheory_CurveSmooth_not_isField_of_mem
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_a2.hex_57.Thm_GlobalTheory_ProperCurve_ringKrullDim_eq_one
import Theorems.hex_68.hex_87.Thm_GlobalTheory_RegGenSmooth_smooth_of_regular
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_RelExp_HolAt_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CechPic
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CurveSmooth
namespace GlobalTheory.CurveSmooth
theorem _root_.solution (K : Type) [Field K] [PerfectField K] (C : Scheme.{0}) [IsIntegral C]
    [Algebra K Γ(C, ⊤)] (hft : LocallyOfFiniteType (strHom K C))
    (h : ∀ U : C.Opens, IsAffineOpen U → Nonempty U → IsDedekindDomain Γ(C, U))
    (U : C.Opens) (hU : IsAffineOpen U) {x : C} (hx : x ∈ U) (hxη : x ≠ genericPoint C) :
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1)
      ((strHom K C).appLE ⊤ U le_top).hom := by
  haveI := h U hU ⟨⟨x, hx⟩⟩
  have hnf := not_isField_of_mem hU hx hxη
  let e := Scheme.ΓSpecIso (CommRingCat.of K)
  have hft' : ((strHom K C).appLE ⊤ U le_top).hom.FiniteType :=
    HasRingHomProperty.appLE @LocallyOfFiniteType (strHom K C) hft ⟨⊤, isAffineOpen_top _⟩
      ⟨U, hU⟩ le_top
  let φ : K →+* Γ(C, U) := (e.inv ≫ (strHom K C).appLE ⊤ U le_top).hom
  have hφ : φ.FiniteType :=
    (RingHom.finiteType_respectsIso.cancel_left_isIso e.inv ((strHom K C).appLE ⊤ U le_top)).2 hft'
  letI := φ.toAlgebra
  haveI : Algebra.FiniteType K Γ(C, U) := hφ
  have hs := GlobalTheory.RegGenSmooth.smooth_of_regular K Γ(C, U) 1 fun m hm => by
    have hne : m ≠ ⊥ := fun h0 => hnf (Ring.isField_iff_maximal_bot.2 (h0 ▸ hm))
    haveI := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain Γ(C, U) hne
      (Localization.AtPrime m)
    refine ⟨inferInstance, ?_⟩
    rw [IsPrincipalIdealRing.ringKrullDim_eq_one _
      (IsDiscreteValuationRing.not_isField (Localization.AtPrime m))]
    rfl
  have hQ : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1) φ :=
    HasRingHomProperty.Spec_iff.1 hs
  exact ((HasRingHomProperty.isLocal_ringHomProperty (@SmoothOfRelativeDimension 1)).respectsIso.cancel_left_isIso
    e.inv ((strHom K C).appLE ⊤ U le_top)).1 hQ
end GlobalTheory.CurveSmooth
