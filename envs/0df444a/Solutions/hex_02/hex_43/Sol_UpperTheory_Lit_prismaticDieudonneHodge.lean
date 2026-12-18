-- Prove2me | solution 1 for UpperTheory.Lit.prismaticDieudonneHodge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T11:34:24.992358+00:00
-- url     : https://prove2.me/submissions/6be320e2-20cf-4fd1-b122-c66656a54465

import Mathlib
import Definitions.hex_06.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDatumBiconnOf
import Definitions.hex_4a.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBFrame
import Definitions.hex_e3.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSumEpsPairingSmul
import Definitions.hex_e5.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasPeriodIntegral
import Definitions.hex_94.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WindowLiftToFontaineAinfMatricesStatement
import Definitions.hex_76.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleGroupDatumOfConnectedDualConnectedStatement
import Definitions.hex_07.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrismaticDieudonneHodgeOfHodgeTateDatumStatement
import Definitions.hex_83.hex_ec.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FarguesExactness_FarguesExactOfPrismatic
import Definitions.hex_46.hex_80.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_PrismaticDieudonne_PrismaticDieudonneHodge
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_5e.Thm_GlobalTheory_ArcConst_isDomain
import Theorems.hex_14.hex_0b.Thm_GlobalTheory_BRing_exists_bFrame
import Theorems.hex_87.hex_be.Thm_GlobalTheory_DatumOfMatrices_hasDatum_of_matrices
import Theorems.hex_72.hex_b6.Thm_GlobalTheory_PDivLat_hasDatum_biconn_of
import Theorems.hex_0c.hex_c9.Thm_GlobalTheory_QLog_WindowMat_window_matrices
import Theorems.hex_da.hex_95.Thm_GlobalTheory_SectionRing_isDomain
import Theorems.hex_6f.hex_9d.Thm_GlobalTheory_T_pDivisibleGroup_datum_of_connected_dual_connected
import Theorems.hex_6a.hex_f8.Thm_GlobalTheory_T_prismaticDieudonneHodge_of_hodgeTateDatum
import Theorems.hex_ea.hex_96.Thm_GlobalTheory_T_window_lift_to_fontaineAinf_matrices
import Theorems.hex_4f.hex_61.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_isDomain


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
open GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open UpperTheory UpperTheory.Lit
namespace UpperTheory.Lit
theorem _root_.solution : GlobalTheory.Published.PrismaticDieudonneHodge := by
  intro p _ C _ _ _ v O _ _ hv _ _ ε hε
  haveI : IsDomain O := hv.hom_inj.isDomain (algebraMap O C)
  have hs : IsPrimitiveSystem ε := fun n => GlobalTheory.Dieudonne.isPrimitiveRoot_untilt_root hε n
  exact GlobalTheory.T.prismaticDieudonneHodge_of_hodgeTateDatum p C v O hv ε hs (GlobalTheory.T.pDivisibleGroup_datum_of_connected_dual_connected p C v O hv ε hs
    (hasDatum_biconn_of GlobalTheory.BRing.exists_bFrame GlobalTheory.QLog.WindowMat.window_matrices GlobalTheory.T.window_lift_to_fontaineAinf_matrices
      GlobalTheory.DatumOfMatrices.hasDatum_of_matrices p C v O hv ε hs))
end UpperTheory.Lit
