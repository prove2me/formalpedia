-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.mirrorDecomp_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:28:52.643402+00:00
-- url     : https://prove2.me/submissions/00b548ba-353f-450a-8092-b85c9a04e966

import Definitions.hex_90.hex_2c.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_MirrorDecomp
import Definitions.hex_8d.hex_61.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MirrorDecomposition
import Theorems.hex_cf.hex_c3.Thm_mirrorDecomp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.C2.MirrorDecomp :=
  mirrorDecomp
end Formalism.FourierDecayAlt.P
