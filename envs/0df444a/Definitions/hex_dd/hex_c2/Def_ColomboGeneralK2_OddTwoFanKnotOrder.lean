-- Prove2me | Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
-- name    : ColomboGeneralK2_OddTwoFanKnotOrder
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T00:40:46.413904+00:00
-- url     : https://prove2.me/theorems/ddc2ba6b-ab8c-4a3a-8480-f89c72ea6336
-- title:
--   Odd Two Fan Knot Order
-- statement:
--   Definitions and structural lemmas for Odd Two Fan Knot Order, from hkjtsgmc79-boop (see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Positivity of Odd Colombo Determinants via B-Spline Collocation and Pfaffian Identities development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanKnotOrder.lean

import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
set_option autoImplicit true
namespace ColomboGeneralK2.Odd
noncomputable section
namespace TwoFanData
variable {m : Nat} (D : TwoFanData m)
def mergeOpenIndex (q : Fin (2 * m)) : Fin (4 * m - 2) :=
  ⟨m - 1 + (q : Nat), by
    have hq := q.isLt
    have hm := D.hm
    omega⟩
end TwoFanData
end
end ColomboGeneralK2.Odd


