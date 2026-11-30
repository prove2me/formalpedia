-- Prove2me | Definitions.hex_5c.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaDMForward
-- name    : GroundTheory_PAdicHodge_ExtRobbaDMForward
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T13:12:59.974809+00:00
-- url     : https://prove2.me/theorems/5cc46057-cdb1-5a89-9d49-4b8c160676c4
-- title:
--   Ext Robba DMForward
-- statement:
--   Definitions and structural lemmas for Ext Robba DMForward, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMForward.lean

import Mathlib
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
open Laurent Filter Topology
namespace TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
end TeichLift
namespace TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
namespace TeichFrob
variable (F : T.TeichFrob)
def fwd (c : ℕ) (z : T.B) : T.B := IsLocalization.Away.invSelf T.π ^ c * F.toB z
end TeichFrob
end TeichLift
namespace TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
namespace TeichFrob
variable {T} (F : T.TeichFrob)
def fwdSum (c : ℕ) (w : T.B) (K : ℕ) : T.B := -∑ k ∈ Finset.range K, (F.fwd c)^[k] w
end TeichFrob
end TeichLift
end GroundTheory.PAdicHodge


