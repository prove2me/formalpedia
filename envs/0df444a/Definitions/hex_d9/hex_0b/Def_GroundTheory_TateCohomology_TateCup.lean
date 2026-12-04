-- Prove2me | Definitions.hex_d9.hex_0b.Def_GroundTheory_TateCohomology_TateCup
-- name    : GroundTheory_TateCohomology_TateCup
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T20:46:29.889021+00:00
-- url     : https://prove2.me/theorems/d90b2429-854f-5974-9c4b-60e4992990da
-- title:
--   Tate Cup
-- statement:
--   Definitions and structural lemmas for Tate Cup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/TateCohomology/TateCup.lean

import Mathlib
import Definitions.hex_e5.hex_9d.Def_GroundTheory_TateCohomology_TateTheorem
import Definitions.hex_19.hex_79.Def_GroundTheory_TateCohomology_TateCupUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open CategoryTheory MonoidalCategory Limits Rep
namespace GroundTheory.GroupCoh
section Transport
universe u
variable {k G : Type u} [CommRing k] [Group G] [Fintype G]
end Transport
section Tate
variable {G : Type} [Group G] [Fintype G] (M : Rep ℤ G) (u : groupCohomology M 2)
  (S : Subgroup G) [Fintype S]
noncomputable def tateResClass : tateCohomology (res S.subtype M) 2 :=
  (tateIsoH (res S.subtype M) 2 2 (by norm_num)).inv.hom
    (groupCohomology.map S.subtype (𝟙 (res S.subtype M)) 2 u)
variable (h1 : ∀ S : Subgroup G, IsZero (groupCohomology (res S.subtype M) 1))
  (h2 : ∀ S : Subgroup G,
    addOrderOf (groupCohomology.map S.subtype (𝟙 (res S.subtype M)) 2 u) = Nat.card S)
  (h3 : ∀ (S : Subgroup G) (y : groupCohomology (res S.subtype M) 2),
    ∃ m : ℤ, y = m • groupCohomology.map S.subtype (𝟙 (res S.subtype M)) 2 u)
include h1 h2 h3
end Tate
end GroundTheory.GroupCoh


