-- Prove2me | Definitions.hex_6a.hex_ff.Def_ColomboGeneralK2_PfAgreement
-- name    : ColomboGeneralK2_PfAgreement
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T00:18:39.574855+00:00
-- url     : https://prove2.me/theorems/6aff66ed-fdcd-597d-a5e4-b733911ffe27
-- title:
--   Pf Agreement
-- statement:
--   Definitions and structural lemmas for Pf Agreement, from hkjtsgmc79-boop (see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Positivity of Odd Colombo Determinants via B-Spline Collocation and Pfaffian Identities development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/PfAgreement.lean

import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Mathlib.Data.List.FinRange
set_option autoImplicit true
namespace ColomboGeneralK2
variable {R I J : Type*} [CommRing R]
def canonicalRows (m : Nat) : List (Fin m) :=
  List.ofFn id
end ColomboGeneralK2


