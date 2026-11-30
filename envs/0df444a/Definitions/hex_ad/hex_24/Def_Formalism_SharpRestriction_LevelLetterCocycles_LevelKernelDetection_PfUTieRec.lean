-- Prove2me | Definitions.hex_ad.hex_24.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfUTieRec
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfUTieRec
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T07:14:00.349475+00:00
-- url     : https://prove2.me/theorems/ad249c84-96c0-5610-9d80-d043d424d84f
-- title:
--   Pf UTie Rec
-- statement:
--   Definitions and structural lemmas for Pf UTie Rec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfUTieRec.lean

import Definitions.hex_7f.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_TeichOnto
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Module IsLocalRing Formalism.MainNotions.N.Ln03
section Loc
variable {l : ℕ} [Fact l.Prime]
end Loc
end Formalism.MainNotions.N.Ln03.Pf


