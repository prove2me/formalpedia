-- Prove2me | solution 1 for GlobalTheory.PetDef.rd_zero_of_petAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:23:17.052566+00:00
-- url     : https://prove2.me/submissions/8cd5459a-30d2-4695-a4f7-f22402f36cc2

import Mathlib
import Definitions.hex_8e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CuspIso
import Definitions.hex_e2.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WellChosen
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_7d.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DenseInterior_23def473f6482931
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_49.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ReadQuot
import Definitions.hex_7b.hex_37.Def_Formalism_LocalToGlobal_ProjectiveLattices_ReadLeaves
import Definitions.hex_c7.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_VolPairExAndFinVol
import Definitions.hex_fd.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsCoreGoodMatch
import Definitions.hex_89.hex_bd.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_LocClauseOfUnifPlaces
import Definitions.hex_c9.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalLevelMulArchimedeanMemNhdsStatement
import Definitions.hex_7f.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfRestrictionsVanishStatement
import Definitions.hex_5d.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RdZeroOfPetAt
import Theorems.hex_93.hex_b0.Thm_GlobalTheory_PetDef_dictLoc_of_good
import Theorems.hex_ee.hex_ef.Thm_GlobalTheory_PetDef_adelAut_good
import Theorems.hex_0a.hex_f0.Thm_GlobalTheory_PetDef_aeDom_good
import Theorems.hex_ee.hex_96.Thm_Formalism_L2_Pj_adelMeas_of_aut
import Theorems.hex_7d.hex_9c.Thm_Formalism_L2_Pj_aesm_of_holSub
import Theorems.hex_8c.hex_2f.Thm_Formalism_L2_Pj_pnorm_eq_of_unit
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_c1.hex_ec.Thm_GlobalTheory_AllWt_lieFacZ_pos
import Theorems.hex_3f.hex_62.Thm_GlobalTheory_AllWt_mem_cuspW
import Theorems.hex_af.hex_5a.Thm_GlobalTheory_AllWt_petE_ne_top
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_1e.hex_b8.Thm_GlobalTheory_GeneratorLaw_Rep_unit
import Theorems.hex_17.hex_4b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_StandardFourierShortSpan_StdFourier_unit
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.HermTools GlobalTheory.Adelic GlobalTheory.CompHS GlobalTheory.CovTop
open GlobalTheory.AllWt (Psi wtOf cuspOn latOn normOn petOn GoodOn GoodW bergOn framesOn)
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.FlagTan (dimFlag)
open GlobalTheory.HSApp
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.PetDef
open MeasureTheory Formalism.L2.Theta Formalism.BasicNotions.TH ReciprocityTheory.ChartRestriction.G.FD Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped Topology TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : Core D} {j : ℕ}
namespace GlobalTheory.PetDef
theorem _root_.solution (Y : Deep T j) {e : ℕ} {o : ℝ} (h : Y.Good e o) (σ : Y.d.c₂.F →+* ℂ)
    (hσ : GoodEmb Y.d.c₂ σ) (G : WTZ D.host.E) (f : Rul Y.d.Xo₂ Y.d.c₂) (hf : f ∈ GlobalTheory.AllWt.cuspW Y.d.Xo₂ Y.d.c₂ Y.U G)
    (h0 : GlobalTheory.AllWt.petAt (Y.U σ) (xiR D) (D.sp.W j) (Y.dict σ) (muQ1 (D.sp.W j)) G f = 0) :
    ∀ k, ∀ z ∈ ((Y.U σ).X k).dom, rdU (Y.U σ) f k z = 0 := by
  have hP : rdU (Y.U σ) f ∈ holSub (Y.U σ).X (GlobalTheory.AllWt.modelWt (Y.U σ) G) := (GlobalTheory.AllWt.mem_cuspW.1 hf).2 σ hσ
  obtain ⟨th, hr, hd, -⟩ := dictLoc_of_good Y h σ hσ
  have hfin := GlobalTheory.AllWt.petE_ne_top (D.sp.W j) (Y.dict σ) (muQ1 (D.sp.W j)) prob_le_one hd.2.2.2.1 hP
  have hE : GlobalTheory.AllWt.petE (D.sp.W j) (Y.dict σ) (muQ1 (D.sp.W j)) (GlobalTheory.AllWt.modelWt (Y.U σ) G) (rdU (Y.U σ) f) = 0 := by
    unfold GlobalTheory.AllWt.petAt at h0
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact absurd h1 (GlobalTheory.AllWt.lieFacZ_pos _ _).ne'
    · exact ((ENNReal.toReal_eq_zero_iff _).1 h1).resolve_right hfin
  have hmeas := aesm_of_holSub (adelMeas_of_aut Y.d.Xo₂ Y.d.c₂ (U := Y.U) (σ := σ) (adelAut_good Y h σ hσ)) _ hP
  have heqn : (fun q : AutQ (D.sp.W j) => GlobalTheory.AllWt.ptN (GlobalTheory.AllWt.modelWt (Y.U σ) G) (rdU (Y.U σ) f) (Y.dict σ q.out)) =
      fun q => ‖onQ (D.sp.W j) (adel (D.sp.W j) (Y.dict σ) (fun _ => (1 : ℂ)) (rdU (Y.U σ) f)) q‖ := by
    funext q
    show ((Y.U σ).X _).pnorm _ _ _ = ‖(1 : ℂ) * rdU (Y.U σ) f _ _‖
    rw [pnorm_eq_of_unit _ _ _ _ (h.unit σ hσ q.out), one_mul]
  have hz : onQ (D.sp.W j) (adel (D.sp.W j) (Y.dict σ) (fun _ => (1 : ℂ)) (rdU (Y.U σ) f)) =ᵐ[muQ1 (D.sp.W j)] 0 := by
    have h2 : eLpNorm (onQ (D.sp.W j) (adel (D.sp.W j) (Y.dict σ) (fun _ => (1 : ℂ)) (rdU (Y.U σ) f))) 2
        (muQ1 (D.sp.W j)) = 0 := by
      rw [← eLpNorm_norm]
      unfold GlobalTheory.AllWt.petE at hE
      rw [heqn] at hE
      exact hE
    exact (eLpNorm_eq_zero_iff hmeas two_ne_zero).1 h2
  exact aeDom_good Y h σ hσ _ _ hP hz
end GlobalTheory.PetDef
