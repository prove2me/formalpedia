-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.thetaZero_logTermJ_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:46:36.066085+00:00
-- url     : https://prove2.me/submissions/29dc62ca-2c6a-4f11-9b23-f0769ba84152

import Mathlib
import Definitions.hex_0b.hex_63.Def_GroundTheory_PAdicHodge_ACrisPhi
import Definitions.hex_4a.hex_6d.Def_GroundTheory_PAdicHodge_FundamentalSeqLog
import Theorems.hex_41.hex_51.Thm_GroundTheory_PAdicHodge_ACris_coe_logTermJ
import Theorems.hex_2c.hex_62.Thm_GroundTheory_PAdicHodge_ACris_coe_thetaZero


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
open GroundTheory GroundTheory.PAdicHodge
open _root_.WittVector
open GroundTheory.PAdicHodge.ACris
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p] [CharZero K]
local notation "𝒪" => normInteger K
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "θ" => fontaineTheta (normInteger K) p
local notation "𝔸" => Localization.Away (p : AInf K p)
local notation "𝔭" => Ideal.span {(p : ACris K p)}
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution {x : AInf K p} (hx : x ∈ pdIdeal K p) {c : 𝒪}
    (hc : θ x = (p : 𝒪) ^ 2 * c) (m : ℕ) :
    thetaZero K p (logTermJ hx (m + 1)) ∈ Ideal.span {(p : 𝒪) ^ 3} := by
  obtain ⟨w, hw⟩ := exists_natCast_mul_eq_pow (K := K) (p := p) (n := m + 2) (k := 2 * m + 1)
    (by omega) (by have := Nat.factorization_lt p (show m + 2 ≠ 0 by omega); omega)
  rw [Ideal.mem_span_singleton']
  refine ⟨(-1) ^ (m + 1) * (θ w * c ^ (m + 2)), Subtype.ext ?_⟩
  have hn1 : ((m + 2 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hf : (m + 2).factorial = (m + 2) * (m + 1).factorial := Nat.factorial_succ (m + 1)
  have e : ((m + 2 : ℕ) : 𝔸) * (((m + 1).factorial : 𝔸) * dpow (m + 2) x) =
      algebraMap (AInf K p) 𝔸 x ^ (m + 2) := by
    rw [← mul_assoc, ← Nat.cast_mul, ← hf, factorial_mul_dpow]
  have e2 := congrArg (thetaAway K p) e
  rw [map_mul, map_natCast, map_pow, thetaAway_algebraMap] at e2
  have hw2 : ((m + 2 : ℕ) : K) * (θ w : K) = (p : K) ^ (2 * m + 1) := by
    have := congrArg (fun a => ((θ a : 𝒪) : K)) hw
    simpa only [map_mul, map_natCast, map_pow, MulMemClass.coe_mul, SubringClass.coe_natCast,
      SubmonoidClass.coe_pow] using this
  have hc2 : (θ x : K) = (p : K) ^ 2 * (c : K) := by
    have := congrArg (fun a : 𝒪 => (a : K)) hc
    simpa only [MulMemClass.coe_mul, SubringClass.coe_natCast, SubmonoidClass.coe_pow] using this
  rw [hc2] at e2
  have e3 : thetaAway K p ((-1) ^ (m + 1) * ((m + 1).factorial : 𝔸) * dpow (m + 1 + 1) x) =
      (-1 : K) ^ (m + 1) * thetaAway K p (((m + 1).factorial : 𝔸) * dpow (m + 2) x) := by
    rw [mul_assoc, map_mul, map_pow, map_neg, map_one]
  rw [coe_thetaZero, coe_logTermJ, e3]
  apply mul_left_cancel₀ hn1
  push_cast at hw2 e2 ⊢
  linear_combination ((-1 : K) ^ (m + 1) * (c : K) ^ (m + 2) * (p : K) ^ 3) * hw2 -
    (-1 : K) ^ (m + 1) * e2
end GroundTheory.PAdicHodge.ACris
