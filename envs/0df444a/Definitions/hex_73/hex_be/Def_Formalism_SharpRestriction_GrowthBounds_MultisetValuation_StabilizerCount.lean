-- Prove2me | Definitions.hex_73.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_StabilizerCount
-- name    : Formalism_SharpRestriction_GrowthBounds_MultisetValuation_StabilizerCount
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T06:27:10.026031+00:00
-- url     : https://prove2.me/theorems/73bebd77-a881-4acd-80c9-ada0e382dc32
-- title:
--   Stabilizer Count
-- statement:
--   Definitions and structural lemmas for Stabilizer Count, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/StabilizerCount.lean

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_0c.hex_19.Def_Formalism_ThetaLogCoordinates_ProductIdealMonotone_ProductIdealProofs_ElementarySymmetricExpBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators Pointwise
namespace Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0 Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ}
def foldY (G : GAtP p) (m : ℕ) (l : List (Fin G.P.nV)) : G.Fn → G.Fn :=
  l.foldr (fun v f => (G.yv v)^[m] ∘ f) id
section Record
open Formalism.BasicNotions
variable {D : Formalism.BasicNotions.D7} {L : SizeData₂ D}
end Record
end Formalism.MainNotions.FormalGroupSystem.Pf


