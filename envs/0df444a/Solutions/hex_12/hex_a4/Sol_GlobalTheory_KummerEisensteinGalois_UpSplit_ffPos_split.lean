-- Prove2me | solution 1 for GlobalTheory.KummerEisensteinGalois.UpSplit.ffPos_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:09:49.774043+00:00
-- url     : https://prove2.me/submissions/e4d775ea-9e63-4fb4-96fd-c7a62917c09e

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_5d.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EePosFalseDvd
import Theorems.hex_bd.hex_f5.Thm_GlobalTheory_KummerEisensteinGalois_UpSplit_ffPos_true
import Theorems.hex_45.hex_69.Thm_GlobalTheory_KummerEisensteinGalois_UpSplit_ffPos_false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
open GlobalTheory GlobalTheory.KummerEisensteinGalois GlobalTheory.KummerEisensteinGalois.UpSplit
open GlobalTheory.KummerEisensteinGalois
variable {K : Type*} [Field K] [CharZero K]
namespace GlobalTheory.KummerEisensteinGalois.UpSplit
theorem _root_.solution (N p m k : ℕ) [hp : Fact p.Prime] (ψ : DirichletCharacter K (p ^ m)) (x t : ℤ) (ζ : K)
    (n : ℕ) (hn : n ≠ 0) :
    ffPos N p m k ψ x t ζ true n = ffPos N p m k ψ x t ζ false n +
      (if p ∣ n then ffPos N p m k ψ ((p : ℤ) * x) t ζ true (n / p) else 0) := by
  have hp0 : 0 < p := hp.out.pos
  rw [ffPos_true, ffPos_false]
  have hsplit : (∑ d ∈ n.divisors, if ¬ p ∣ n / d then ffTerm N p m k ψ x t ζ n d else 0) =
      (∑ d ∈ n.divisors, if ¬ p ∣ d ∧ ¬ p ∣ n / d then ffTerm N p m k ψ x t ζ n d else 0) +
      ∑ d ∈ n.divisors, if p ∣ d ∧ ¬ p ∣ n / d then ffTerm N p m k ψ x t ζ n d else 0 := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro d _
    by_cases h1 : p ∣ d <;> by_cases h2 : p ∣ n / d <;> simp [h1, h2]
  rw [hsplit]
  congr 1
  split_ifs with hpn
  · obtain ⟨n', rfl⟩ := hpn
    have hn' : n' ≠ 0 := by rintro rfl; simp at hn
    rw [Nat.mul_div_cancel_left _ hp0, ffPos_true]
    symm
    have h1 : ∀ e ∈ n'.divisors, (if ¬ p ∣ n' / e then ffTerm N p m k ψ ((p : ℤ) * x) t ζ n' e else 0) =
        (fun d => if p ∣ d ∧ ¬ p ∣ (p * n') / d then ffTerm N p m k ψ x t ζ (p * n') d else 0) (p * e) := by
      intro e _
      simp only [dvd_mul_right, true_and, Nat.mul_div_mul_left _ _ hp0]
      congr 1
      simp only [ffTerm, Nat.mul_div_mul_left _ _ hp0]
      push_cast
      ring_nf
    rw [sum_congr rfl h1, ← sum_image (f := fun d => if p ∣ d ∧ ¬ p ∣ (p * n') / d then ffTerm N p m k ψ x t ζ (p * n') d else 0)
      (g := fun e => p * e) (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp0 h)]
    apply sum_subset
    · intro d hd
      simp only [mem_image, Nat.mem_divisors] at hd ⊢
      obtain ⟨e, ⟨he, _⟩, rfl⟩ := hd
      exact ⟨Nat.mul_dvd_mul_left p he, by simpa using And.intro hp0.ne' hn'⟩
    · intro d hd hnd
      simp only [mem_image, Nat.mem_divisors, not_exists, not_and] at hd hnd
      split_ifs with hc
      · exfalso
        obtain ⟨e, rfl⟩ := hc.1
        exact hnd e ⟨(Nat.mul_dvd_mul_iff_left hp0).mp hd.1, hn'⟩ rfl
      · rfl
  · apply sum_eq_zero
    intro d hd
    rw [if_neg]
    rintro ⟨h1, _⟩
    exact hpn (h1.trans (Nat.dvd_of_mem_divisors hd))
end GlobalTheory.KummerEisensteinGalois.UpSplit
