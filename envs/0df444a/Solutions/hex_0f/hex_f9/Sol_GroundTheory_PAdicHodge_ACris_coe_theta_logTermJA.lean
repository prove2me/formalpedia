-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.coe_theta_logTermJA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:41:12.585597+00:00
-- url     : https://prove2.me/submissions/14ea5604-e8d3-4d8f-a452-f0c81bbd5e2b

import Mathlib
import Definitions.hex_79.hex_3a.Def_GroundTheory_PAdicHodge_WAKummerEps
import Definitions.hex_4a.hex_6d.Def_GroundTheory_PAdicHodge_FundamentalSeqLog
import Definitions.hex_bb.hex_4b.Def_GroundTheory_PAdicHodge_FundamentalSeqBCris
import Definitions.hex_2d.hex_ee.Def_GroundTheory_PAdicHodge_ACrisFrobFixed
import Definitions.hex_2d.hex_07.Def_GroundTheory_PAdicHodge_WAKummerLog
import Theorems.hex_a7.hex_e4.Thm_GroundTheory_PAdicHodge_ACris_thetaAway_dpow_eq
import Theorems.hex_41.hex_51.Thm_GroundTheory_PAdicHodge_ACris_coe_logTermJ
import Theorems.hex_2c.hex_62.Thm_GroundTheory_PAdicHodge_ACris_coe_thetaZero
import Theorems.hex_87.hex_8b.Thm_GroundTheory_PAdicHodge_ACris_theta_of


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
open _root_.WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p]
local notation "𝒪" => normInteger K
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "θ" => fontaineTheta (normInteger K) p
local notation "𝔸" => Localization.Away (p : AInf K p)
local notation "𝔭" => Ideal.span {(p : ACris K p)}
variable [CharZero K]
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution {x : AInf K p} (hx : x ∈ pdIdeal K p) (n : ℕ) :
    ((theta K p (logTermJA hx n) : 𝒪) : K) = (-1) ^ n * ((θ x : 𝒪) : K) ^ (n + 1) / ((n + 1 : ℕ) : K) := by
  rw [logTermJA, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, theta_of,
    coe_thetaZero, coe_logTermJ, map_mul, map_mul, map_pow, map_neg, map_one, map_natCast,
    thetaAway_dpow_eq, Nat.factorial_succ, Nat.cast_mul]
  have h1 : ((n.factorial : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  have h2 : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 n.succ_ne_zero
  field_simp
end GroundTheory.PAdicHodge.ACris
