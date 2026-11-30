-- Prove2me | Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
-- name    : ColomboGeneralK2_OddStaircasePromotion
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T00:39:14.503043+00:00
-- url     : https://prove2.me/theorems/4d0f7919-8ee0-41e7-84c9-4bb43791911d
-- title:
--   Odd Staircase Promotion
-- statement:
--   Definitions and structural lemmas for Odd Staircase Promotion, from hkjtsgmc79-boop (see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Positivity of Odd Colombo Determinants via B-Spline Collocation and Pfaffian Identities development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
set_option autoImplicit true
namespace ColomboGeneralK2.Odd
def prefixOrderEmb {a b n : Nat} (e : Fin (a + b) ↪o Fin n) : Fin a ↪o Fin n :=
  (Fin.castAddOrderEmb b).comp e
def suffixOrderEmb {a b n : Nat} (e : Fin (a + b) ↪o Fin n) : Fin b ↪o Fin n :=
  (Fin.natAddOrderEmb a).comp e
def HasAdjacentGap {k n : Nat} (e : Fin (k + 1) ↪o Fin n) : Prop :=
  ∃ i : Fin k, (e i.castSucc : Nat) + 1 < (e i.succ : Nat)
def embeddingDispersion {k n : Nat} (e : Fin (k + 1) ↪o Fin n) : Nat :=
  ∑ i : Fin k,
    ((e (Fin.succ i) : Nat) - ((e (Fin.castSucc i) : Nat) + 1))
end ColomboGeneralK2.Odd


