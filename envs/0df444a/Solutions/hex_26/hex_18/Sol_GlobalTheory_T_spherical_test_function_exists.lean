-- Prove2me | solution 1 for GlobalTheory.T.spherical_test_function_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T22:22:10.595215+00:00
-- url     : https://prove2.me/submissions/cbc07539-431e-4874-a6be-ed7545024a0c

import Mathlib
import Definitions.hex_ef.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SphericalTestFunctionExists
import Definitions.hex_86.hex_dc.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_IsEpCont
import Definitions.hex_e5.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SphericalTestFunctionExistsStatement
import Theorems.hex_4f.hex_12.Thm_GlobalTheory_CompanionTheory_RgEisTestSph_testSph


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
theorem _root_.solution : PositivityTheory.RgEis.TestSph := by
  first | exact @GlobalTheory.CompanionTheory.RgEisTestSph.testSph | exact GlobalTheory.CompanionTheory.RgEisTestSph.testSph | (intros; apply GlobalTheory.CompanionTheory.RgEisTestSph.testSph <;> assumption)
end _root_.GlobalTheory.T
