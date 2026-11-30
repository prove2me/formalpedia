-- Prove2me | solution 1 for GroundTheory.PAdicHodge.tilt_mul_left_cancel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:33:20.117943+00:00
-- url     : https://prove2.me/submissions/9c433ddb-39ea-4fef-aa15-9668f8722f36

import Mathlib
import Definitions.hex_5c.hex_c6.Def_GroundTheory_PAdicHodge_BStPeriod
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_79.hex_3a.Def_GroundTheory_PAdicHodge_WAKummerEps
import Theorems.hex_7e.hex_51.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_untilt_eq_zero_iff
import Theorems.hex_2c.hex_59.Thm_GroundTheory_PAdicHodge_iterate_frobSymm_mul
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open Ideal WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "φi" => RingEquiv.symm (_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p)
attribute [local instance] GroundTheory.PAdicHodge.instNeZeroPowPrime
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
namespace GroundTheory.PAdicHodge
theorem _root_.solution {x a b : 𝒪♭} (hx : x ≠ 0) (h : x * a = x * b) : a = b := by
  refine tilt_ext_untilt fun n => ?_
  have h1 := congrArg (fun y => PreTilt.untilt (φi^[n] y)) h
  simp only [iterate_frobSymm_mul, map_mul] at h1
  have hx0 : PreTilt.untilt (φi^[n] x) ≠ 0 := by
    intro h0
    rw [IsPerfectoidField.untilt_eq_zero_iff] at h0
    apply hx
    have h2 := congrArg (fun y => (_root_.frobeniusEquiv 𝒪♭ p)^[n] y) h0
    rwa [Function.LeftInverse.iterate (fun y => RingEquiv.apply_symm_apply _ y) n x,
      Function.iterate_fixed (map_zero _) n] at h2
  exact mul_left_cancel₀ hx0 h1
end GroundTheory.PAdicHodge
