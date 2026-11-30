-- Prove2me | solution 1 for GlobalTheory.FiniteOrderUnipotent.prime_order
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:54:51.339617+00:00
-- url     : https://prove2.me/submissions/d1555cc6-dfd7-4744-b558-928896a348fb

import Mathlib
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOrderUnipotentAutDivisiblePrimaryEqId
import Theorems.hex_c2.hex_04.Thm_GlobalTheory_FiniteOrderUnipotent_end_mul_apply
import Theorems.hex_c9.hex_97.Thm_GlobalTheory_FiniteOrderUnipotent_end_add_apply
import Theorems.hex_2c.hex_7d.Thm_GlobalTheory_FiniteOrderUnipotent_end_nsmul_apply
import Theorems.hex_a3.hex_8d.Thm_GlobalTheory_FiniteOrderUnipotent_end_neg_apply
import Theorems.hex_a1.hex_2c.Thm_GlobalTheory_FiniteOrderUnipotent_end_zero_apply
import Theorems.hex_07.hex_0b.Thm_GlobalTheory_FiniteOrderUnipotent_inj_core
import Theorems.hex_d6.hex_89.Thm_GlobalTheory_FiniteOrderUnipotent_binom_identity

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
theorem _root_.solution {g : ℕ} (hg : g.Prime) (hprim : ∀ x : A, ∃ j : ℕ, g ^ j • x = 0)
    (hdiv : ∀ x : A, ∃ y : A, g • y = x)
    (B : AddMonoid.End A) (k : ℕ) (hkg : k + 2 ≤ g) (hB : B ^ g = 1)
    (hk : ∀ x : A, g • x = 0 → ((B - 1) ^ k) x = 0) : B = 1 := by
  obtain ⟨e, rfl⟩ : ∃ e, g = k + e + 2 := ⟨g - k - 2, by omega⟩
  set N := B - 1 with hN
  have hBN : B = N + 1 := by rw [hN, sub_add_cancel]
  set V : AddMonoid.End A :=
    ∑ m ∈ range (k + e), ((k + e + 2).choose (m + 2) / (k + e + 2)) • N ^ m with hV
  have hid := binom_identity N (k + e) hg
  rw [← hBN, hB] at hid
  have hid' : (k + e + 2) • N + ((k + e + 2) • (N ^ 2 * V) + N ^ (k + e + 2)) = 0 := by
    rw [eq_comm, add_assoc, add_assoc, add_eq_left] at hid
    exact hid
  have hNV : Commute N V :=
    Commute.sum_right _ _ _ fun m _ => ((Commute.refl N).pow_right m).smul_right _
  choose d hd using hdiv
  let M : AddMonoid.End A :=
    { toFun := fun y => (N ^ k) (d y)
      map_zero' := hk _ (hd 0)
      map_add' := fun a b => by
        rw [← map_add, ← sub_eq_zero, ← map_sub]
        apply hk
        rw [smul_sub, smul_add, hd, hd, hd, sub_self] }
  have hMy : ∀ y, M y = (N ^ k) (d y) := fun y => rfl
  have hMN : ∀ y, M (N y) = N (M y) := by
    intro y
    rw [hMy, hMy, ← end_mul_apply N, (Commute.self_pow N k).eq, end_mul_apply,
      ← sub_eq_zero, ← map_sub]
    apply hk
    rw [smul_sub, hd, ← map_nsmul, hd, sub_self]
  have hcM : Commute N M := by
    show N * M = M * N
    ext y
    exact (hMN y).symm
  have hcZ : Commute N (-(V + N ^ e * M)) :=
    (hNV.add_right (((Commute.refl N).pow_right e).mul_right hcM)).neg_right
  rw [← sub_eq_zero]
  ext y
  have h0 := congrArg (fun F : AddMonoid.End A => F (d y)) hid'
  simp only [end_add_apply, end_nsmul_apply, end_mul_apply, end_zero_apply] at h0
  rw [← map_nsmul, hd, ← map_nsmul, ← map_nsmul, hd] at h0
  have hpow : N ^ (k + e + 2) = N ^ e * N * N * N ^ k := by
    rw [← pow_succ, ← pow_succ, ← pow_add]
    congr 1
    omega
  rw [hpow, end_mul_apply, end_mul_apply, end_mul_apply, ← hMy, ← hMN, sq, end_mul_apply,
    ← end_mul_apply N V, hNV.eq, end_mul_apply] at h0
  have hx : 1 • (N y) = N ((-(V + N ^ e * M)) (N y)) := by
    rw [one_smul, end_neg_apply, map_neg, end_add_apply, end_mul_apply, map_add, eq_neg_iff_add_eq_zero]
    rw [← end_mul_apply N (N ^ e), ← pow_succ', pow_succ, end_mul_apply]
    exact h0
  exact inj_core hprim N _ hcZ k 1 (Nat.coprime_one_left _) hk _ hx
end GlobalTheory.FiniteOrderUnipotent
