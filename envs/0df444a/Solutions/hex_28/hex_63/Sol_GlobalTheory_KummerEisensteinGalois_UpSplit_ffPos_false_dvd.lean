-- Prove2me | solution 1 for GlobalTheory.KummerEisensteinGalois.UpSplit.ffPos_false_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:02:50.459087+00:00
-- url     : https://prove2.me/submissions/2b1cbbd7-230e-49c3-99ff-9fea33a202a3

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_5d.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EePosFalseDvd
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
    (n : ℕ) (hpn : p ∣ n) : ffPos N p m k ψ x t ζ false n = 0 := by
  rw [ffPos_false]
  apply sum_eq_zero
  intro d hd
  rw [if_neg]
  rintro ⟨h1, h2⟩
  rw [← Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)] at hpn
  rcases (Nat.Prime.dvd_mul hp.out).mp hpn with h | h
  · exact h1 h
  · exact h2 h
end GlobalTheory.KummerEisensteinGalois.UpSplit
