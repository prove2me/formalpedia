-- Prove2me | Definitions.hex_7a.hex_bd.Def_Development_EtaleCohomology_EtaleSheaves_EtaleSpreading_LiftPolys
-- name    : Development_EtaleCohomology_EtaleSheaves_EtaleSpreading_LiftPolys
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T16:56:08.662929+00:00
-- url     : https://prove2.me/theorems/7abdf2c2-85b0-5c6a-aaa3-aae1f50dfca5
-- title:
--   Lift Polys
-- statement:
--   Definitions and structural lemmas for Lift Polys, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtaleSpreading/LiftPolys.lean

import Definitions.hex_fc.hex_6d.Def_Development_EtaleCohomology_EtaleSheaves_EtaleSpreading_EtSpreadsOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits
namespace LateralTheory.E.SpreadPf.Lift
variable {J : Type} [SmallCategory J] [IsFiltered J] {D : J ⥤ CommRingCat.{0}} {c : Cocone D}
end LateralTheory.E.SpreadPf.Lift


