-- Prove2me | solution 1 for GlobalTheory.ThetaBound.Ext.exists_restrict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:28:30.349683+00:00
-- url     : https://prove2.me/submissions/22ac0604-71bb-45d0-b109-7e5bbfaa2e16

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_27.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointBaseChangeLaws
import Definitions.hex_e9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFramedPointBaseChangeAlgHom
import Definitions.hex_f8.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ThreeTermComplexOfProjectiveCechModel
import Definitions.hex_ed.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CommonEigenvectorsFlatBaseChange
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_79.hex_17.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNeZeroIff
import Definitions.hex_d7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcFramedPointUniqueAndBaseChange
import Definitions.hex_6c.hex_85.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_DegenerationDataBaseChangesExistPid
import Definitions.hex_3e.hex_af.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsFramedPointOfArcBaseChange
import Definitions.hex_61.hex_87.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsLetterRingBaseChange
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_da.hex_f5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LieFreePf
import Definitions.hex_d1.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThetaFramePf
import Definitions.hex_bc.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_GenBridgeA
import Definitions.hex_ee.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_BaseChangeHomTopBijective
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_ab.hex_53.Thm_GlobalTheory_ArcPull_IsBC_injective
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaBound GlobalTheory.ThetaBound.Ext
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.ThetaBound.Ext
theorem _root_.solution (T T' : CDVR) (iT : T.Fr →+* T'.Fr) (e : ℕ)
    (h : ∀ a : T.Fr, vV T'.V (iT a) = (e : ℤ) * vV T.V a) :
    ∃ φ : T.V →+* T'.V, ∀ a, algebraMap T'.V T'.Fr (φ a) = iT (algebraMap T.V T.Fr a) := by
  classical
  have key : ∀ a : T.V, iT (algebraMap T.V T.Fr a) ∈ (algebraMap T'.V T'.Fr).range := by
    intro a
    by_cases hx : iT (algebraMap T.V T.Fr a) = 0
    · rw [hx]; exact zero_mem _
    have ha : algebraMap T.V T.Fr a ≠ 0 := fun h0 => hx (by rw [h0, map_zero])
    have h1 := h (algebraMap T.V T.Fr a)
    unfold vV valV at h1
    have hle : (IsDiscreteValuationRing.maximalIdeal T.V).valuation (FractionRing T.V)
        (algebraMap T.V T.Fr a) ≤ 1 :=
      (IsDiscreteValuationRing.maximalIdeal T.V).valuation_le_one (K := FractionRing T.V) a
    have hne : (IsDiscreteValuationRing.maximalIdeal T.V).valuation (FractionRing T.V)
        (algebraMap T.V T.Fr a) ≠ 0 := (Valuation.ne_zero_iff _).mpr ha
    have hne' : (IsDiscreteValuationRing.maximalIdeal T'.V).valuation (FractionRing T'.V)
        (iT (algebraMap T.V T.Fr a)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
    have hlog : WithZero.log ((IsDiscreteValuationRing.maximalIdeal T.V).valuation (FractionRing T.V)
        (algebraMap T.V T.Fr a)) ≤ 0 := (WithZero.log_le_iff_le_exp hne).mpr hle
    have hpos : (0 : ℤ) ≤ (e : ℤ) * -WithZero.log ((IsDiscreteValuationRing.maximalIdeal T.V).valuation
        (FractionRing T.V) (algebraMap T.V T.Fr a)) :=
      mul_nonneg (Int.natCast_nonneg e) (neg_nonneg.mpr hlog)
    have hlog' : WithZero.log ((IsDiscreteValuationRing.maximalIdeal T'.V).valuation (FractionRing T'.V)
        (iT (algebraMap T.V T.Fr a))) ≤ 0 := by linarith
    have hle' := (WithZero.log_le_iff_le_exp hne').mp hlog'
    obtain ⟨b, hb⟩ := IsDiscreteValuationRing.exists_lift_of_le_one (A := T'.V) (K := FractionRing T'.V) hle'
    exact ⟨b, hb⟩
  let g : T'.V →+* (algebraMap T'.V T'.Fr).range := (algebraMap T'.V T'.Fr).rangeRestrict
  have hg : Function.Bijective g :=
    ⟨fun x y hxy => IsFractionRing.injective T'.V T'.Fr (congrArg Subtype.val hxy),
      (algebraMap T'.V T'.Fr).rangeRestrict_surjective⟩
  let eq := RingEquiv.ofBijective g hg
  refine ⟨eq.symm.toRingHom.comp ((iT.comp (algebraMap T.V T.Fr)).codRestrict _ key), fun a => ?_⟩
  have h2 : g (eq.symm ⟨_, key a⟩) = ⟨_, key a⟩ := eq.apply_symm_apply _
  exact congrArg Subtype.val h2
end GlobalTheory.ThetaBound.Ext
