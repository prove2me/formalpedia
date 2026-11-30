-- Prove2me | Definitions.hex_ad.hex_17.Def_ColomboGeneralK2_OddTwoFanCondensationSupport
-- name    : ColomboGeneralK2_OddTwoFanCondensationSupport
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T00:41:43.523452+00:00
-- url     : https://prove2.me/theorems/ad17382b-6e76-5116-84ac-6a928c5ba633
-- title:
--   Odd Two Fan Condensation Support
-- statement:
--   Definitions and structural lemmas for Odd Two Fan Condensation Support, from hkjtsgmc79-boop (see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Positivity of Odd Colombo Determinants via B-Spline Collocation and Pfaffian Identities development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanCondensationSupport.lean

import Definitions.hex_42.hex_88.Def_ColomboGeneralK2_OddTwoFanWidthOne
import Definitions.hex_88.hex_7a.Def_ColomboGeneralK2_OddTwoFanWindowDJ
set_option autoImplicit true
namespace ColomboGeneralK2.Odd
noncomputable section
namespace FanMinorWindow
variable {m : Nat} {D : TwoFanData m}
end FanMinorWindow
end
end ColomboGeneralK2.Odd


