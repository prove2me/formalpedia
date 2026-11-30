-- Prove2me | solution 1 for UpperTheory.V.Pa.detection
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:23:21.032999+00:00
-- url     : https://prove2.me/submissions/96cb2046-ea98-4158-9aa8-8d071ef0d171

import Definitions.hex_76.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_FrameWith
import Definitions.hex_3a.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_DetAsm
import Definitions.hex_de.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_EllClosed
import Definitions.hex_c8.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AutomorphicDetection_Detection
import Theorems.hex_07.hex_09.Thm_UpperTheory_V_Pa_Det_detAsm
import Theorems.hex_67.hex_27.Thm_UpperTheory_V_Pa_Det_ellClosed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa
namespace UpperTheory.V.Pa
theorem _root_.solution :
    UpperTheory.V.Pa.Detection := by
  intro l _ F n x k hl hε S _ hS z hz h0
  refine UpperTheory.V.Pa.Det.detAsm k hl hε z hz fun σ hσ => ?_
  exact closure_minimal (t := {σ : F.G₀ | ell k x.A σ z = 0}) h0 (UpperTheory.V.Pa.Det.ellClosed k z hz) (hS hσ)
end UpperTheory.V.Pa
