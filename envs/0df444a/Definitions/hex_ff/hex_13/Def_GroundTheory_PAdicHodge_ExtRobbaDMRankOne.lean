-- Prove2me | Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
-- name    : GroundTheory_PAdicHodge_ExtRobbaDMRankOne
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T12:24:19.998466+00:00
-- url     : https://prove2.me/theorems/ff131374-b080-4b86-a50f-b7974d8a75a4
-- title:
--   Ext Robba DMRank One
-- statement:
--   Definitions and structural lemmas for Ext Robba DMRank One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMRankOne.lean

import Mathlib
import Definitions.hex_5f.hex_9b.Def_GroundTheory_PAdicHodge_ExtRobbaFrob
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
set_option linter.unusedSectionVars false
namespace GroundTheory.PAdicHodge
open Polynomial Laurent Filter Topology
section Roots
variable {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
end Roots
namespace TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
namespace TeichFrob
variable {T} (F : T.TeichFrob)
def approx (w : Γ) (r : ℕ → L → L) : ℕ → Γ
  | 0 => 0
  | n + 1 => approx w r n +
      T.π ^ n * T.teich (r n (T.coeff (F.φ (approx w r n) - w * approx w r n) n))
def approxCoeff (w : Γ) (r : ℕ → L → L) (n : ℕ) : L :=
  r n (T.coeff (F.φ (F.approx w r n) - w * F.approx w r n) n)
variable {F}
variable (F)
end TeichFrob
end TeichLift
namespace TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
namespace TeichFrob
variable {T} (F : T.TeichFrob)
end TeichFrob
end TeichLift
end GroundTheory.PAdicHodge


