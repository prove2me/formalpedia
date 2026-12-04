-- Prove2me | solution 1 for PositivityTheory.KRealA.fock_second_action_eq_derivation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:30:00.436262+00:00
-- url     : https://prove2.me/submissions/7e57f0e4-f90c-4a46-98e7-97ef27aada26

import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNontrivialLiftModule
import Definitions.hex_60.hex_c6.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreLM
import Definitions.hex_ed.hex_99.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_Tensor
import Definitions.hex_fc.hex_1b.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_KRealAsmOne
import Theorems.hex_14.hex_a0.Thm_PositivityTheory_KRealA_omAct_eq
import Theorems.hex_34.hex_ad.Thm_PositivityTheory_KReal_omAct_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH GlobalTheory.RealLift GlobalTheory.FockQuot ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real
open PositivityTheory PositivityTheory.KRealA
namespace PositivityTheory.KRealA
theorem _root_.solution (P Q R S : ℕ) : FockH1Action.fockAct2 P Q R S = fockAct2 P Q R S := by
  rw [FockH1Action.fockAct2, fockAct2, omAct_eq]
end PositivityTheory.KRealA
