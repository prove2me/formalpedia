-- Prove2me | Definitions.hex_42.hex_88.Def_ColomboGeneralK2_OddTwoFanWidthOne
-- name    : ColomboGeneralK2_OddTwoFanWidthOne
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T00:41:29.192958+00:00
-- url     : https://prove2.me/theorems/428843dd-05fa-4a07-8360-43e83734697f
-- title:
--   Odd Two Fan Width One
-- statement:
--   Definitions and structural lemmas for Odd Two Fan Width One, from hkjtsgmc79-boop (see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Positivity of Odd Colombo Determinants via B-Spline Collocation and Pfaffian Identities development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanWidthOne.lean

import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
set_option autoImplicit true
namespace ColomboGeneralK2.Odd
noncomputable section
namespace FanMinorWindow
variable {m : Nat} {D : TwoFanData m}
end FanMinorWindow
end
end ColomboGeneralK2.Odd


