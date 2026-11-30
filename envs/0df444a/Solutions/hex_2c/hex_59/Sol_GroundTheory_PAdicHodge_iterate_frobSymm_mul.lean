-- Prove2me | solution 1 for GroundTheory.PAdicHodge.iterate_frobSymm_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T05:18:31.400571+00:00
-- url     : https://prove2.me/submissions/b8373dc5-22d4-4442-a162-a217c84a8ef5

import Mathlib
import Definitions.hex_03.hex_eb.Def_GroundTheory_PAdicHodge_UntiltFrobeniusEquivSymmEpsilonNeOne
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois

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
open Ideal WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝕎𝒪♭" => WittVector p (PreTilt (normInteger ℂ_[p]) p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔪" => maximalIdeal (BDeRhamPlus (normInteger ℂ_[p]) p)
local notation "φi" => RingEquiv.symm (_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p)
namespace GroundTheory.PAdicHodge
theorem _root_.solution (x y : 𝒪♭) (n : ℕ) : φi^[n] (x * y) = φi^[n] x * φi^[n] y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_mul, Function.iterate_succ_apply',
      Function.iterate_succ_apply']
end GroundTheory.PAdicHodge
