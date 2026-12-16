-- Prove2me | solution 1 for GlobalTheory.CoverDescSpan.cover_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T16:54:34.521918+00:00
-- url     : https://prove2.me/submissions/76ec9f70-f0a8-41a5-9347-fae2fa603b29

import Mathlib
import Definitions.hex_1c.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IntFormsSubset
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_01.hex_00.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulVecMemIdealLatHat
import Definitions.hex_fd.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightTranslationLiftEqLevelMoveUnitConst
import Definitions.hex_60.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MovedSectionReadingEqMovedFrameReading
import Definitions.hex_21.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MemCuspFormsOfMultipleRationalIsometryMove
import Definitions.hex_15.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoversOfHalves
import Definitions.hex_36.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseCoverFramesDifferByRationalIsometry
import Definitions.hex_5f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCoverDictionaryAdelicElementComponent
import Definitions.hex_d6.hex_78.Def_Development_AbelianVarietyTheory_Counterexamples_ThetaValuation_CongruenceSpanLevel
import Definitions.hex_3e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoverFormLevelInvariantMemSpanBaseForms
import Theorems.hex_67.hex_75.Thm_GlobalTheory_CoverDescSpan_IsOrthFr_mem_dom
import Theorems.hex_6d.hex_0d.Thm_GlobalTheory_CoverDescSpan_exists_carries
import Theorems.hex_77.hex_50.Thm_GlobalTheory_CoverDescSpan_of_carries_id
import Theorems.hex_02.hex_85.Thm_GlobalTheory_CoverDescSpan_rdU_of_carries_id
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_50.hex_9e.Thm_GlobalTheory_GeoLevel_four_dvd_finrank_and_det_eq_pm_one
import Theorems.hex_f7.hex_88.Thm_GlobalTheory_GeoLevel_model_space_of_lawsJ
import Theorems.hex_9c.hex_f5.Thm_GlobalTheory_GeoLevel_rdU_move_eq
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_9a.hex_5f.Thm_GlobalTheory_LevelCusp_IsMatch_mem_dom
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_92.hex_b0.Thm_GlobalTheory_TupleCover_iotaOK_and_frame
import Theorems.hex_80.hex_50.Thm_GlobalTheory_UnitConst_isMatch_symm
import Theorems.hex_65.hex_50.Thm_GlobalTheory_UnitConst_lact_cast_lact
import Theorems.hex_04.hex_fc.Thm_GlobalTheory_UnitConst_lact_one_cast
import Theorems.hex_f6.hex_f9.Thm_GlobalTheory_UnitConst_one_le_rank
import Theorems.hex_b9.hex_6f.Thm_GlobalTheory_ZH_ParTranslate_exists_carries
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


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
open GlobalTheory GlobalTheory.CoverDescSpan
open NumberField IsDedekindDomain CategoryTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open GlobalTheory.LevelCusp (IsMatch)
open GlobalTheory.Dict (castFr)
open GlobalTheory.DictMove (Carries)
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open GlobalTheory.CoverRead GlobalTheory.Member GlobalTheory.FinalJoin
variable {T : CoreJ D} {j : ℕ} {σ : T.Q.c.F →+* ℂ}
  {θ : (D.host.E →+* ℂ) → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)}
set_option maxHeartbeats 1000000
namespace GlobalTheory.CoverDescSpan
theorem _root_.solution (hT : LawsJ T) (hj : InR D j) (hσ : GoodEmb T.Q.c σ) (hr : (T.V j σ).rank = D.R.r)
    (hθ : ∀ τ, Formalism.MainNotions.StandardLattice.IsInfEmb τ (θ τ)) (C : Cover T j σ) (hC : C.IsUnif) (h δ u : GA D (T.V j σ))
    (hδ : δ ∈ GQ (T.V j σ)) (hu : u ∈ GinfC (T.V j σ)) :
    (C.dict₂ (δ * h * u)).1 = (C.dict₂ h).1 ∧ ∀ a n, Dom a n → ∀ f ∈ sec C.d.Xo₂ C.d.c₂ a n,
      rdU C.U₂ f (C.dict₂ (δ * h * u)).1 (C.dict₂ (δ * h * u)).2 =
        rdU C.U₂ f (C.dict₂ h).1 (rmul (C.dict₂ h).2 (realFr (T.V j σ) hr θ (T.x₀ j σ) u _)) := by
  obtain ⟨-, hA, hinc, hU, hdom, hr', g, e, F, ik, φ, th, hW, hth, hD⟩ := hC
  obtain ⟨hio, hx⟩ := GlobalTheory.TupleCover.iotaOK_and_frame T hT j hj σ hσ _ rfl hr
  have hpq := GlobalTheory.UnitConst.one_le_rank hT hj
  have hσ₂ : GoodEmb C.d.c₂ C.σ₂ := by
    rw [← hinc] at hσ
    exact hσ
  have hx₀ : ∀ k, IsOrthogonalFrame (C.U₂.X k) (T.x₀ j σ) := fun k τ hτ => by
    rw [(hW k).1, (hU.2.1 k).1]
    exact hx τ (((hU.2.1 k).2 τ).1 hτ)
  have hE : ∀ k, GlobalTheory.UnitConst.ExactAt (Formalism.L2.PjFree.Unf.ofPj C.U₂) k := fun k => by
    obtain ⟨hxi, φD, h1, h2, h3⟩ := GlobalTheory.GeoLevel.model_space_of_lawsJ D T hT j hj σ hσ (T.dict j σ 1).1
    obtain ⟨_, hW₁⟩ := hT.modelW j hj σ hσ
    rw [(hW₁ _).2, ← (hW k).2] at hxi h3
    rw [(hW₁ _).1, ← (hW k).1] at h3
    obtain ⟨h4, h5⟩ := GlobalTheory.GeoLevel.four_dvd_finrank_and_det_eq_pm_one D
    intro δ hm
    exact GlobalTheory.GeoLevel.rdU_move_eq _ _ _ _ _ _ C.σ₂ _ (Formalism.L2.PjFree.Unf.ofPj C.U₂) hσ₂ hU k φD h1 h2 h3 hxi δ hm
      ((h5 _ _ δ hm).imp_right fun e => ⟨e, h4⟩)
  obtain ⟨a, hc, hfr⟩ := exists_carries hU hW hth hD hθ hx₀ h δ u hδ hu
  refine ⟨(of_carries_id hσ₂ hU hpq hA hD.1.2 hc).1.symm, fun w n hw f hf => ?_⟩
  have hy := (GlobalTheory.UnitConst.isMatch_symm hc.mt).mem_dom (hdom (δ * h * u))
  rw [hfr, GlobalTheory.UnitConst.lact_cast_lact, inv_mul_cancel, GlobalTheory.UnitConst.lact_one_cast] at hy
  rw [hfr]
  exact rdU_of_carries_id hσ₂ hU hpq hA hD.1.2 hE hc hw hf hy
end GlobalTheory.CoverDescSpan
