-- Prove2me | Definitions.hex_e9.hex_8d.Def_NRR_OddSphereDegree_MonodromyCharacter
-- name    : NRR_OddSphereDegree_MonodromyCharacter
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T11:55:21.71053+00:00
-- url     : https://prove2.me/theorems/e98d59a1-16e3-58f7-9a5e-162ee00735d2
-- title:
--   Monodromy Character
-- statement:
--   Definitions and structural lemmas for Monodromy Character, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/MonodromyCharacter.lean

import Definitions.hex_83.hex_86.Def_NRR_OddSphereDegree_MonodromyNontrivial
set_option autoImplicit true
noncomputable section
namespace SphereOddDegree
open CategoryTheory
noncomputable def classifyingHomAb (n : ℕ) (x : RP n) :
    Abelianization (FundamentalGroup (RP n) x) →* Multiplicative (ZMod 2) :=
  Abelianization.lift (classifyingHom n x)
end SphereOddDegree


