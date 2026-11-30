-- Prove2me | solution 1 for GlobalTheory.T.kernel_row_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:57:03.10731+00:00
-- url     : https://prove2.me/submissions/7faf4130-6521-4ff0-af0d-0bcfe6852834

import Mathlib
import Definitions.hex_af.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelRowExists
import Definitions.hex_8c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorRapid
import Definitions.hex_a2.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelRowExistsStatement
import Theorems.hex_ac.hex_0d.Thm_GlobalTheory_CompanionTheory_KerFc_rowExists_of_factor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.CompanionTheory.KerFc.FactorRapid → GlobalTheory.CompanionTheory.KerFc.EvAdj → GlobalTheory.CompanionTheory.KerFc.RowExists := by
  first | exact @GlobalTheory.CompanionTheory.KerFc.rowExists_of_factor | exact GlobalTheory.CompanionTheory.KerFc.rowExists_of_factor | (intros; apply GlobalTheory.CompanionTheory.KerFc.rowExists_of_factor <;> assumption)
end _root_.GlobalTheory.T
