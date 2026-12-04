-- Prove2me | solution 1 for Formalism.L2.AlgTh.kerFrame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:02:51.788703+00:00
-- url     : https://prove2.me/submissions/76e2f38f-26df-4502-8e8a-3b9831586d0b

import Definitions.hex_94.hex_db.Def_Formalism_LocalToGlobal_AlgebraicTheory_ColBoundOfPaths
import Definitions.hex_53.hex_51.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_XiConn
import Definitions.hex_4f.hex_47.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_EigenFrameDualOf
import Definitions.hex_65.hex_78.Def_ReciprocityTheory_EigenFrames_EigenPf
import Definitions.hex_7d.hex_80.Def_Formalism_LocalToGlobal_AlgebraicTheory_SplitPlaceScaledBound
import Theorems.hex_7e.hex_5d.Thm_Formalism_L2_AlgTh_eigenFrameDual
import Theorems.hex_15.hex_09.Thm_Formalism_L2_AlgTh_kerFrame_of
import Theorems.hex_c1.hex_5c.Thm_ReciprocityTheory_EigenFramesTheory_eigenFrameDual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.AlgTh
namespace Formalism.L2.AlgTh
theorem _root_.solution : KerFrame := kerFrame_of eigenFrameDual
end Formalism.L2.AlgTh
