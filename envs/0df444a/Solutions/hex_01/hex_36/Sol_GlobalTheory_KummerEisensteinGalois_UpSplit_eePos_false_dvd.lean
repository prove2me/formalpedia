-- Prove2me | solution 1 for GlobalTheory.KummerEisensteinGalois.UpSplit.eePos_false_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:02:43.350469+00:00
-- url     : https://prove2.me/submissions/01b004cb-12a5-47ce-83a4-dfd74d79ec7d

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_5d.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EePosFalseDvd
import Theorems.hex_c7.hex_01.Thm_GlobalTheory_KummerEisensteinGalois_UpSplit_eePos_false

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
theorem _root_.solution (N p m : ℕ) [hp : Fact p.Prime] (ψ : DirichletCharacter K (p ^ m)) (t : ℤ) (ζ : K)
    (n : ℕ) (hpn : p ∣ n) : eePos N p m ψ t ζ false n = 0 := by
  rw [eePos_false]
  apply sum_eq_zero
  intro d hd
  rw [if_neg]
  rintro ⟨h1, h2⟩
  rw [← Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)] at hpn
  rcases (Nat.Prime.dvd_mul hp.out).mp hpn with h | h
  · exact h1 h
  · exact h2 h
end GlobalTheory.KummerEisensteinGalois.UpSplit
