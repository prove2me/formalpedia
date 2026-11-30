-- Prove2me | solution 1 for GlobalTheory.FiniteOrderUnipotent.inj_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:48:52.30683+00:00
-- url     : https://prove2.me/submissions/045f1cff-eb07-4610-ad75-9336d9112615

import Mathlib
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOrderUnipotentAutDivisiblePrimaryEqId
import Theorems.hex_c2.hex_04.Thm_GlobalTheory_FiniteOrderUnipotent_end_mul_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open GlobalTheory.FiniteOrderUnipotent
open Finset
variable {A : Type} [AddCommGroup A]
namespace GlobalTheory.FiniteOrderUnipotent
theorem _root_.solution {g : ℕ} (hprim : ∀ x : A, ∃ j : ℕ, g ^ j • x = 0)
    (N Z : AddMonoid.End A) (hc : Commute N Z) (k c : ℕ) (hcg : Nat.Coprime c g)
    (hk : ∀ x : A, g • x = 0 → (N ^ k) x = 0) :
    ∀ x : A, c • x = N (Z x) → x = 0 := by
  intro x hx
  obtain ⟨j, hj⟩ := hprim x
  induction j generalizing x with
  | zero => simpa using hj
  | succ j ih =>
    have hgx : g • x = 0 := by
      apply ih (g • x)
      · rw [smul_comm, hx, ← map_nsmul, ← map_nsmul]
      · rw [← mul_smul, ← pow_succ]; exact hj
    have key : ∀ i : ℕ, c ^ i • x = ((N * Z) ^ i) x := by
      intro i
      induction i with
      | zero => simp
      | succ i ih2 =>
        rw [pow_succ', mul_smul, ih2, ← map_nsmul, hx, pow_succ, end_mul_apply, end_mul_apply]
    have hck : c ^ k • x = 0 := by
      rw [key k, hc.mul_pow k, end_mul_apply]
      apply hk
      rw [← map_nsmul, hgx, map_zero]
    have h1 := addOrderOf_dvd_of_nsmul_eq_zero hck
    have h2 := addOrderOf_dvd_of_nsmul_eq_zero hgx
    have h3 := Nat.dvd_gcd h1 h2
    rw [Nat.Coprime.gcd_eq_one (hcg.pow_left k)] at h3
    exact AddMonoid.addOrderOf_eq_one_iff.mp (Nat.dvd_one.mp h3)
end GlobalTheory.FiniteOrderUnipotent
