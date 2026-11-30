-- Prove2me | Definitions.hex_97.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaFixedBridge
-- name    : GroundTheory_PAdicHodge_ExtRobbaFixedBridge
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T19:40:35.546001+00:00
-- url     : https://prove2.me/theorems/97f26378-5de0-579d-b4e7-9d5224478cb4
-- title:
--   Ext Robba Fixed Bridge
-- statement:
--   Definitions and structural lemmas for Ext Robba Fixed Bridge, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaFixedBridge.lean

import Mathlib
import Definitions.hex_41.hex_0a.Def_GroundTheory_PAdicHodge_ExtRobbaFixedTerm
import Definitions.hex_ab.hex_d3.Def_GroundTheory_PAdicHodge_ExtRobbaFixedSum
import Theorems.hex_08.hex_12.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_convAll__B_zpow_b3247acf8a88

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
open Laurent Filter Topology UniformSpace
namespace TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
def fixRad : Set.Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
def tildeOf (b : T.B) (hb : T.ConvAll b) : T.RobbaTilde := T.ofRad fixRad (T.ofAll b hb fixRad)
variable {T}
theorem convAll_πB : T.ConvAll T.πB := by
  have := convAll_πB_zpow (T := T) 1
  rwa [zpow_one] at this
def shiftCorr (τ : AddAut T.B) (s : ℤ) (b : T.B) : T.B :=
  if 0 ≤ s then ∑ l ∈ Finset.range s.toNat, ((l : ℤ) • τ) b
  else -∑ l ∈ Finset.range (-s).toNat, ((-((l : ℤ) + 1)) • τ) b
namespace TeichFrob
variable (F : T.TeichFrob)
def tildeW (y : T.RobbaTilde) : T.RobbaTilde := T.πTilde * F.tildeFrob y
end TeichFrob
namespace TeichFrob
variable (F : T.TeichFrob)
end TeichFrob
end TeichLift
end GroundTheory.PAdicHodge


