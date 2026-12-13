-- Prove2me | solution 1 for ElliottHalberstam.sum_psiMod_sub_thetaMod_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:21:06.222431+00:00
-- url     : https://prove2.me/submissions/380254a2-5728-464b-8729-32dcdb19e49d

import Mathlib
import Definitions.hex_c3.hex_af.Def_EH_ThetaForm
import Theorems.hex_b9.hex_45.Thm_ElliottHalberstam_sum_card_classes_le
import Theorems.hex_3a.hex_fb.Thm_ElliottHalberstam_psiMod_sub_thetaMod
import Theorems.hex_1e.hex_34.Thm_ElliottHalberstam_card_properPowers_le
import Theorems.hex_b3.hex_cd.Thm_ElliottHalberstam_natLog_le
import Theorems.hex_f3.hex_d1.Thm_ElliottHalberstam_pairSum_le

section
open Finset Real ArithmeticFunction

namespace ElliottHalberstam

theorem psiMod_sub_thetaMod_le {x : ℝ} (hx : 1 ≤ x) (q : ℕ) (a : ZMod q) :
    psiMod x q a - thetaMod x q a ≤ Real.log x * #(properPowers ⌊x⌋₊ q a) := by
  rw [psiMod_sub_thetaMod, mul_comm, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun n hn ↦ ?_
  rw [properPowers, mem_filter, mem_Ioc] at hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.1.1
  have hnx : (n : ℝ) ≤ x :=
    (Nat.cast_le.2 hn.1.2).trans (Nat.floor_le (by linarith))
  exact vonMangoldt_le_log.trans (Real.log_le_log (by linarith) hnx)

end ElliottHalberstam
end

open Finset Real ArithmeticFunction
open ElliottHalberstam
theorem solution {x : ℝ} (hx : 1 ≤ x) (Q : ℕ) (a : ∀ q : ℕ, ZMod q) {T : ℝ}
    (hT : 0 < T) :
    ∑ q ∈ Icc 1 Q, (psiMod x q (a q) - thetaMod x q (a q)) ≤
      2 * (2 + Real.log x) ^ 2 * (Q * (T + 1) + 8 * x * (2 + Real.log x) ^ 2 / T) := by
  set X := ⌊x⌋₊ with hX
  have hXx : (X : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  set ℓ := 2 + Real.log x with hℓ
  set R : ℝ := Q * (T + 1) + 8 * x * ℓ ^ 2 / T with hR
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  set c : ℕ → ℕ → ℕ := fun k q ↦ #{m ∈ Icc 1 (kroot k X) | ((m ^ k : ℕ) : ZMod q) = a q} with hc
  have hk : ∀ k ∈ Icc 2 (Nat.log 2 X), ∑ q ∈ Icc 1 Q, (c k q : ℝ) ≤ R := by
    intro k hk
    rw [mem_Icc] at hk
    have h := sum_card_classes_le (M := Icc 1 (kroot k X)) (f := fun m ↦ m ^ k)
      (fun m _ m' _ h ↦ Nat.pow_left_injective (by omega) h) Q a hT
    beta_reduce at h
    refine h.trans ?_
    rw [hR]
    have hp := pairSum_le hk.1 hk.2 hXx
    have : 2 * ((∑ p ∈ Icc 1 (kroot k X) ×ˢ Icc 1 (kroot k X),
        #(p.2 ^ k - p.1 ^ k).divisors : ℕ) : ℝ) / T ≤ 8 * x * ℓ ^ 2 / T := by
      rw [div_le_div_iff_of_pos_right hT]; linarith
    linarith
  have hcount : ∑ q ∈ Icc 1 Q, (#(properPowers X q (a q)) : ℝ) ≤ 2 * ℓ * R := by
    calc ∑ q ∈ Icc 1 Q, (#(properPowers X q (a q)) : ℝ)
        ≤ ∑ q ∈ Icc 1 Q, ∑ k ∈ Icc 2 (Nat.log 2 X), (c k q : ℝ) :=
          sum_le_sum fun q _ ↦ by exact_mod_cast card_properPowers_le X q (a q)
      _ = ∑ k ∈ Icc 2 (Nat.log 2 X), ∑ q ∈ Icc 1 Q, (c k q : ℝ) := sum_comm
      _ ≤ ∑ _k ∈ Icc 2 (Nat.log 2 X), R := sum_le_sum hk
      _ = #(Icc 2 (Nat.log 2 X)) * R := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 2 * ℓ * R := by
          refine mul_le_mul_of_nonneg_right ?_ hR0
          have h1 : (#(Icc 2 (Nat.log 2 X)) : ℝ) ≤ Nat.log 2 X := by
            rw [Nat.card_Icc]; exact_mod_cast (by omega : Nat.log 2 X + 1 - 2 ≤ Nat.log 2 X)
          have h2 := natLog_le hx hXx
          rw [hℓ]; linarith
  calc ∑ q ∈ Icc 1 Q, (psiMod x q (a q) - thetaMod x q (a q))
      ≤ ∑ q ∈ Icc 1 Q, Real.log x * #(properPowers X q (a q)) :=
        sum_le_sum fun q _ ↦ psiMod_sub_thetaMod_le hx q (a q)
    _ = Real.log x * ∑ q ∈ Icc 1 Q, (#(properPowers X q (a q)) : ℝ) := by rw [mul_sum]
    _ ≤ ℓ * (2 * ℓ * R) :=
        mul_le_mul (by rw [hℓ]; linarith) hcount (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
          (by rw [hℓ]; linarith)
    _ = 2 * ℓ ^ 2 * R := by ring
