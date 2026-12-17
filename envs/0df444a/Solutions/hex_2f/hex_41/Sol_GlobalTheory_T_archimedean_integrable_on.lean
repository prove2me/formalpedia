-- Prove2me | solution 1 for GlobalTheory.T.archimedean_integrable_on
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:42:12.635681+00:00
-- url     : https://prove2.me/submissions/263dfca0-a8d8-4853-88c1-6652b1ec10c4

import Mathlib
import Definitions.hex_ed.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanIntegrableOn
import Definitions.hex_fa.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothHermCombLine
import Definitions.hex_27.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanIntegrableOnStatement
import Theorems.hex_46.hex_8d.Thm_GlobalTheory_CompanionTheory_MixZ_archIntegrableOn_of_resK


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
theorem _root_.solution : ReciprocityTheory.ChartRestriction.G.Geo.ResK.ResKStatement → GlobalTheory.CompanionTheory.MixZ.ArchIntegrableOn := by
  first | exact @GlobalTheory.CompanionTheory.MixZ.archIntegrableOn_of_resK | exact GlobalTheory.CompanionTheory.MixZ.archIntegrableOn_of_resK | (intros; apply GlobalTheory.CompanionTheory.MixZ.archIntegrableOn_of_resK <;> assumption)
end _root_.GlobalTheory.T
