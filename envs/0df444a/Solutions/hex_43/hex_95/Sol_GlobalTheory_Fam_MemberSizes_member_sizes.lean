-- Prove2me | solution 1 for GlobalTheory.Fam.MemberSizes.member_sizes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:04:21.117728+00:00
-- url     : https://prove2.me/submissions/d8c72885-1065-4279-a214-4a48a1692d41

import Definitions.hex_a7.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PtRows
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BrgStdR
import Definitions.hex_57.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsScaleWithBoundedGamma
import Definitions.hex_a8.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdmissibleRanksAllMembersStatement
import Definitions.hex_58.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DegreeHypothesisAllMembersStatement
import Definitions.hex_f2.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DataNonvanishingAllMembersStatement
import Definitions.hex_11.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TypeFrameAllMembersStatement
import Definitions.hex_f1.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RankConditionAllMembersStatement
import Definitions.hex_50.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LargeGapAllMembersStatement
import Definitions.hex_fc.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConstantsExistForBundle
import Theorems.hex_b5.hex_cd.Thm_GlobalTheory_Fam_MemberSizes_sizes
import Theorems.hex_bc.hex_3a.Thm_Formalism_FourierDecayAlt_P_SliceLastLevel_sizes
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_50.hex_96.Thm_Formalism_LFunctionChainParameters_LatticeToWeightTransfer_Model_sizes
import Theorems.hex_b8.hex_f4.Thm_Formalism_MainNotions_BesselShellMomentBounds_sizes
import Theorems.hex_79.hex_0f.Thm_Formalism_MainNotions_NearParameterGap_sizes
import Theorems.hex_9e.hex_97.Thm_GlobalTheory_Mem_Top_Ctx_Over_sizes
import Theorems.hex_09.hex_13.Thm_GlobalTheory_SplitPrimeChoice_sizes


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Fc GlobalTheory.MiS GlobalTheory.Fam
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Fam GlobalTheory.Fam.MemberSizes
variable (hL : GlobalTheory.Published.LocalLanglandsGL) (p : Bl.Prm hL)
namespace GlobalTheory.Fam.MemberSizes
theorem _root_.solution : ∀ (hL : GlobalTheory.Published.LocalLanglandsGL) (p : Bl.Prm hL) (F G H : ℝ → ℝ → ℝ),
    GlobalTheory.Fc.RowE (Bl.IsGoodE p.s) (Bl.IsLinked p) (fun _ D O _ _ => ∃ C' Cl Cg CT : ℝ, F Cg CT ≤ C' ∧ G Cg CT ≤ Cl ∧
      H Cg CT ≤ O.L.sc.L ∧ GlobalTheory.Core.Rk.HD D O.L.sc.L C' Cl Cg (1 / 4) 3 (1 / 2) CT ∧ GlobalTheory.Core.Rk.IsScaleWithBoundedGamma D O.L.sc.L C' ∧
      (∀ u, GlobalTheory.Core.Rk.RankMu D u) ∧ GlobalTheory.Core.Rk.BigGap D ∧ 1 ≤ D.R.rS) :=
  fun hL p F G H => sizes hL p F G H
end GlobalTheory.Fam.MemberSizes
