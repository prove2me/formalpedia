-- Prove2me | Definitions.hex_f6.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TopOddNeEndAny
-- name    : Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TopOddNeEndAny
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T13:50:38.912191+00:00
-- url     : https://prove2.me/theorems/f6f558d8-3bc1-5403-9515-83a092b46f73
-- title:
--   Top Odd Ne End Any
-- statement:
--   Definitions and structural lemmas for Top Odd Ne End Any, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/TopOddNeEndAny.lean

import Definitions.hex_3f.hex_1e.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MultMk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
section Mk
variable {X : Loc} [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra (WF X.p X.n') O]
end Mk
section Deg
variable {X : Loc}
end Deg
section Sums
variable {X : Loc}
end Sums
end Formalism.MainNotions.ColumnSystems.Pf


