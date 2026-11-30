-- Prove2me | solution 1 for GlobalTheory.T.mahler_bound_of_degree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:43:20.898443+00:00
-- url     : https://prove2.me/submissions/5761ddbe-4feb-4045-a9b6-f455ba0b575b

import Mathlib
import Definitions.hex_03.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MahlerBoundOfDegree
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_27.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MahlerBoundOfDegreeStatement
import Theorems.hex_64.hex_cd.Thm_GlobalTheory_CompanionTheory_Cutoff_mahler_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : DegBdd → DegRat → MahlerC → Mahler := by
  first | exact @GlobalTheory.CompanionTheory.Cutoff.mahler_of | exact GlobalTheory.CompanionTheory.Cutoff.mahler_of | (intros; apply GlobalTheory.CompanionTheory.Cutoff.mahler_of <;> assumption)
end _root_.GlobalTheory.T
