-- Prove2me | Definitions.hex_60.hex_9e.Def_GroundTheory_PAdicHodge_ExtRobbaDMLinear
-- name    : GroundTheory_PAdicHodge_ExtRobbaDMLinear
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T12:40:51.319006+00:00
-- url     : https://prove2.me/theorems/609edc85-b3b0-5f48-ab3b-7b954b456e62
-- title:
--   Ext Robba DMLinear
-- statement:
--   Definitions and structural lemmas for Ext Robba DMLinear, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMLinear.lean

import Mathlib
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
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
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
namespace TeichFrob
variable (F : T.TeichFrob)
def linApprox (α γ y : Γ) (r : ℕ → L → L) : ℕ → Γ
  | 0 => 0
  | n + 1 => linApprox α γ y r n + T.π ^ n * T.teich (r n
      (T.coeff (α * F.φ (linApprox α γ y r n) - γ * linApprox α γ y r n - y) n))
def linCoeff (α γ y : Γ) (r : ℕ → L → L) (n : ℕ) : L :=
  r n (T.coeff (α * F.φ (F.linApprox α γ y r n) - γ * F.linApprox α γ y r n - y) n)
variable {F}
end TeichFrob
end TeichLift
namespace TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
namespace TeichFrob
variable {F : T.TeichFrob}
variable (F)
end TeichFrob
end TeichLift
end GroundTheory.PAdicHodge


