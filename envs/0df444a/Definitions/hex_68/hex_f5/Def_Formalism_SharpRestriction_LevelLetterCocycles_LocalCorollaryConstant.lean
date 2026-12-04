-- Prove2me | Definitions.hex_68.hex_f5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalCorollaryConstant
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_LocalCorollaryConstant
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T14:39:20.900131+00:00
-- url     : https://prove2.me/theorems/68f52e97-fd3b-5cd5-b2d2-0fc411752f82
-- title:
--   Local Corollary Constant
-- statement:
--   Definitions and structural lemmas for Local Corollary Constant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalCorollaryConstant.lean

import Definitions.hex_3e.hex_6a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalTheoremOfInputs
import Theorems.hex_e3.hex_12.Thm_Formalism_MainNotions_N_Ln03_corollary_local_exists_constant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.N.Ln03
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br
def localCorollaryConstant : ℝ := Classical.choose corollary_local_exists_constant
end Formalism.MainNotions.N.Ln03


