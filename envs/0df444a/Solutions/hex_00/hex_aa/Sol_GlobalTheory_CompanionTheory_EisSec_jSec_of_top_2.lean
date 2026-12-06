-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.EisSec.jSec_of_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T20:47:45.005109+00:00
-- url     : https://prove2.me/submissions/1fb30e3a-54f6-4ce3-b901-56f2e836d3bc

import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_57.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TriangularLowerRightDiag
import Theorems.hex_b2.hex_7f.Thm_GlobalTheory_CompanionTheory_EisSec_jSec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisSec
open PositivityTheory.RgEis PositivityTheory.RgEis.So GroundTheory.Global
namespace GlobalTheory.CompanionTheory.EisSec
theorem _root_.solution : JTop → JSec := fun _ => jSec
end GlobalTheory.CompanionTheory.EisSec
