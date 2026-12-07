-- Prove2me | solution 1 for GlobalTheory.ThK.cuspidalSpectrumGL_of_KP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:54:10.290658+00:00
-- url     : https://prove2.me/submissions/6c015789-cdd6-44d8-80b1-2b37ee23d5dd

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_03.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KpImpliesCuspidalSpectrumGL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ThK
namespace GlobalTheory.ThK
theorem _root_.solution : GlobalTheory.ThK.KP → GlobalTheory.Published.CuspidalSpectrumGL :=
  fun h => h.cuspidalSpectrumGL
end GlobalTheory.ThK
