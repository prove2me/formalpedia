-- Prove2me | Definitions.hex_4a.hex_6d.Def_GroundTheory_PAdicHodge_FundamentalSeqLog
-- name    : GroundTheory_PAdicHodge_FundamentalSeqLog
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T11:56:29.093625+00:00
-- url     : https://prove2.me/theorems/4a6d8f5d-777f-50e2-a595-d2b30bc76e55
-- title:
--   Fundamental Seq Log
-- statement:
--   Definitions and structural lemmas for Fundamental Seq Log, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeqLog.lean

import Mathlib
import Definitions.hex_0b.hex_63.Def_GroundTheory_PAdicHodge_ACrisPhi
import Theorems.hex_0d.hex_6c.Thm_GroundTheory_PAdicHodge_ACris_dpow_mul
import Theorems.hex_19.hex_c7.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_surjective_fontaineTheta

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
open _root_.WittVector
namespace ACris
section PD
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p]
local notation "𝒪" => normInteger K
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "θ" => fontaineTheta (normInteger K) p
local notation "𝔸" => Localization.Away (p : AInf K p)
local notation "φ" => WittVector.frobeniusEquiv p (PreTilt (normInteger K) p)
local notation "𝔭" => Ideal.span {(p : ACris K p)}
local notation "𝔭₀" => Ideal.span {(p : ACrisZero K p)}
theorem dpow_zero_right {n : ℕ} (hn : n ≠ 0) : dpow n (0 : AInf K p) = 0 := by
  rw [dpow, map_zero, zero_pow hn, mul_zero]
variable (K p) in

def pdIdeal : Ideal (AInf K p) where
  carrier := {x | ∀ n : ℕ, dpow n x ∈ ACrisZero K p}
  add_mem' {x y} hx hy n := by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [dpow_add]
    exact Subalgebra.sum_mem _ fun k _ => Subalgebra.mul_mem _ (hx k) (hy (n - k))
  zero_mem' n := by
    rcases n with _ | n
    · rw [dpow_zero]; exact Subalgebra.one_mem _
    · rw [dpow_zero_right n.succ_ne_zero]; exact Subalgebra.zero_mem _
  smul_mem' c x hx n := by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [smul_eq_mul, mul_comm, dpow_mul]
    exact Subalgebra.mul_mem _ (hx n) (Subalgebra.pow_mem _ (Subalgebra.algebraMap_mem _ c) n)
theorem ker_le_pdIdeal : RingHom.ker θ ≤ pdIdeal K p := fun _ hx n => dpow_mem hx n
theorem natCast_p_mem_pdIdeal : (p : AInf K p) ∈ pdIdeal K p := fun n => by
  obtain ⟨w, hw⟩ := exists_dpow_p_mul (K := K) (p := p) n 1
  rw [mul_one] at hw
  rw [hw]
  exact Subalgebra.algebraMap_mem _ w
theorem mem_pdIdeal_of_theta_mem {z : AInf K p} (hz : θ z ∈ Ideal.span {(p : 𝒪)}) :
    z ∈ pdIdeal K p := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hz
  obtain ⟨b, hb⟩ := IsPerfectoidField.surjective_fontaineTheta (K := K) p c
  have hk : z - (p : AInf K p) * b ∈ RingHom.ker θ := by
    rw [RingHom.mem_ker, map_sub, map_mul, map_natCast, hb, ← hc, mul_comm, sub_self]
  have h := add_mem (ker_le_pdIdeal hk) (Ideal.mul_mem_right b _ natCast_p_mem_pdIdeal)
  rwa [sub_add_cancel] at h
theorem one_add_pow_sub_one_mem_pdIdeal {z : AInf K p} (hz : z ∈ pdIdeal K p) :
    (1 + z) ^ p - 1 ∈ pdIdeal K p := by
  have h := geom_sum_mul (1 + z) p
  rw [add_sub_cancel_left] at h
  rw [← h]
  exact Ideal.mul_mem_left _ _ hz
def dpowJ {x : AInf K p} (hx : x ∈ pdIdeal K p) (n : ℕ) : ACrisZero K p :=
  ⟨dpow n x, hx n⟩
def logTermJ {x : AInf K p} (hx : x ∈ pdIdeal K p) (n : ℕ) : ACrisZero K p :=
  (-1) ^ n * (n.factorial : ACrisZero K p) * dpowJ hx (n + 1)
theorem logTermJ_mem {x : AInf K p} (hx : x ∈ pdIdeal K p) {k n : ℕ} (h : p * k ≤ n) :
    logTermJ hx n ∈ 𝔭₀ ^ k :=
  Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (natCast_mem_pow (pow_dvd_factorial h)))
def logTermJA {x : AInf K p} (hx : x ∈ pdIdeal K p) (n : ℕ) : ACris K p :=
  algebraMap (ACrisZero K p) (ACris K p) (logTermJ hx n)
theorem exists_isAdicSum_logTermJA {x : AInf K p} (hx : x ∈ pdIdeal K p) :
    ∃ s, IsAdicSum 𝔭 (logTermJA hx) s :=
  exists_isAdicSum fun k => ⟨p * k, fun _ hn => algebraMap_mem_pow (logTermJ_mem hx hn)⟩
def logJ {x : AInf K p} (hx : x ∈ pdIdeal K p) : ACris K p :=
  (exists_isAdicSum_logTermJA hx).choose
theorem mu_mem_pdIdeal {x : 𝒪♭} (hx : PreTilt.untilt x - 1 ∈ Ideal.span {(p : 𝒪)}) :
    AInf.mu (K := K) x ∈ pdIdeal K p :=
  mem_pdIdeal_of_theta_mem (by rwa [AInf.mu, map_sub, fontaineTheta_teichmuller, map_one])
def logTeich {x : 𝒪♭} (hx : PreTilt.untilt x - 1 ∈ Ideal.span {(p : 𝒪)}) : ACris K p :=
  logJ (mu_mem_pdIdeal hx)
end PD
section Theta
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p] [CharZero K]
local notation "𝒪" => normInteger K
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "θ" => fontaineTheta (normInteger K) p
local notation "𝔸" => Localization.Away (p : AInf K p)
local notation "𝔭" => Ideal.span {(p : ACris K p)}
end Theta
end ACris
end GroundTheory.PAdicHodge


