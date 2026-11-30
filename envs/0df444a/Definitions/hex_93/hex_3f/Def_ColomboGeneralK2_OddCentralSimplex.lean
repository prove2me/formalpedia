-- Prove2me | Definitions.hex_93.hex_3f.Def_ColomboGeneralK2_OddCentralSimplex
-- name    : ColomboGeneralK2_OddCentralSimplex
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T00:31:52.854732+00:00
-- url     : https://prove2.me/theorems/933f1f96-323d-5c15-8fe8-c281cdfe4936
-- title:
--   Odd Central Simplex
-- statement:
--   Definitions and structural lemmas for Odd Central Simplex, from hkjtsgmc79-boop (see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Positivity of Odd Colombo Determinants via B-Spline Collocation and Pfaffian Identities development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddCentralSimplex.lean

import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
import Definitions.hex_fa.hex_5d.Def_ColomboGeneralK2_OddOrderedChamber
import Mathlib.MeasureTheory.Measure.OpenPos
set_option autoImplicit true
namespace ColomboGeneralK2.Odd
open MeasureTheory
noncomputable section
def firstIndex {m : Nat} (hm : 0 < m) : Fin m := ⟨0, hm⟩
def lastIndex {m : Nat} (hm : 0 < m) : Fin m := ⟨m - 1, by omega⟩
end
end ColomboGeneralK2.Odd


