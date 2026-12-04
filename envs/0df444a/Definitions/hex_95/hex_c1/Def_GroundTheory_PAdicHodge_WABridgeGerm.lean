-- Prove2me | Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
-- name    : GroundTheory_PAdicHodge_WABridgeGerm
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T10:37:16.136298+00:00
-- url     : https://prove2.me/theorems/95c148d8-261c-50e2-8380-d9b22c42ad79
-- title:
--   WABridge Germ
-- statement:
--   Definitions and structural lemmas for WABridge Germ, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridgeGerm.lean

import Mathlib
import Definitions.hex_a4.hex_88.Def_GroundTheory_PAdicHodge_WABridgeCris
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob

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
namespace WABridge
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
variable (p) in

def allRad : Subring (𝓣).RobbaTilde := ⨅ ρ : Set.Ioo (0 : ℝ) 1, ((𝓣).ofRad ρ).range
theorem mem_allRad {x : (𝓣).RobbaTilde} :
    x ∈ allRad p ↔ ∀ ρ : Set.Ioo (0 : ℝ) 1, x ∈ ((𝓣).ofRad ρ).range := by
  rw [allRad, Subring.mem_iInf]
variable (p) in

def ainfTilde : AInf ℂ_[p] p →+* (𝓣).RobbaTilde :=
  ((𝓣).ofRad (rhoMid p)).comp ((awayToExt p (rhoMid p)).comp (algebraMap (AInf ℂ_[p] p) 𝔸))
def rep {x : (𝓣).RobbaTilde} (hx : x ∈ allRad p) (ρ : Set.Ioo (0 : ℝ) 1) : (𝓣).RobbaExt ρ :=
  (mem_allRad.1 hx ρ).choose
def tn {x : (𝓣).RobbaTilde} (hx : x ∈ allRad p) (r : Set.Ioo (0 : ℝ) 1) : ℝ :=
  (𝓣).extNorm r (topRad r) (rep hx r)
section Decay
variable {m : ℕ} (C : Matrix (Fin m) (Fin m) (AInf ℂ_[p] p))
  {y : Fin m → (teichLift ℂ_[p] p).RobbaTilde}
  (hy : ∀ i, (frob ℂ_[p] p).tildeFrob (y i) =
    ∑ j, (p : (teichLift ℂ_[p] p).RobbaTilde) * ainfTilde p (C i j) * y j)
  (ha : ∀ i, y i ∈ allRad p)
end Decay
end WABridge
end GroundTheory.PAdicHodge


