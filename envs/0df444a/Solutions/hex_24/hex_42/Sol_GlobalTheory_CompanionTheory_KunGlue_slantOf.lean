-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KunGlue.slantOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:03:02.448868+00:00
-- url     : https://prove2.me/submissions/013485d4-fe81-40d6-a065-e78b52ab03a8

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_6e.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HodgeXD
import Definitions.hex_92.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KuennethProductProperSmoothStatement
import Definitions.hex_93.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KuennethIsoProperSmoothStatement
import Definitions.hex_53.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SlantOf
import Theorems.hex_29.hex_c5.Thm_GlobalTheory_T_kuenneth_product_proper_smooth
import Theorems.hex_ac.hex_45.Thm_GlobalTheory_T_slant_of_hodge_kuenneth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KunGlue
namespace GlobalTheory.CompanionTheory.KunGlue
theorem _root_.solution : CrystallineSemistableComparison.Onto.TopRes → CrystallineSemistableComparison.Onto.SlantOf :=
  fun hT hS hM hC hZ hA hK => GlobalTheory.T.slant_of_hodge_kuenneth hT hS (fun K _ _ X X' P q q' _ _ _ _ p₁ p₂ hP h₁ h₂ =>
    GlobalTheory.T.kuenneth_product_proper_smooth hS hM hC hZ hA hK K X X' P q q' p₁ p₂ hP h₁ h₂)
end GlobalTheory.CompanionTheory.KunGlue
