-- Prove2me | Definitions.hex_3b.hex_e0.Def_GroundTheory_PAdicHodge_ExtRobbaDMApprox
-- name    : GroundTheory_PAdicHodge_ExtRobbaDMApprox
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T13:38:05.196165+00:00
-- url     : https://prove2.me/theorems/3be09e43-ce7b-591a-ba4a-2ee69db2a11a
-- title:
--   Ext Robba DMApprox
-- statement:
--   Definitions and structural lemmas for Ext Robba DMApprox, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMApprox.lean

import Mathlib
import Definitions.hex_5c.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaDMForward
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
section Seq
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
end Seq
def fwdConst (q c : ℕ) (ρ : ℝ) : ℝ := ⨆ k : ℕ, ρ ^ (-((c * k : ℕ) : ℤ)) * (1 / 2 : ℝ) ^ (q ^ k - 1)
namespace TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
end TeichLift
namespace TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
namespace TeichFrob
variable (F : T.TeichFrob)
end TeichFrob
end TeichLift
end GroundTheory.PAdicHodge


