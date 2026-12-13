-- Prove2me | solution 1 for ElliottHalberstam.EPsi_le_trivial
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:22:08.118319+00:00
-- url     : https://prove2.me/submissions/f6913158-19a0-4e02-8a3b-60151f3d22d3

import Mathlib
import Definitions.hex_d4.hex_64.Def_EH_SiegelWalfiszReduction
import Theorems.hex_c5.hex_9b.Thm_ElliottHalberstam_card_class_le
import Theorems.hex_9f.hex_26.Thm_ElliottHalberstam_inv_totient_le

section
open Finset ArithmeticFunction

namespace ElliottHalberstam

/-- `ψ(V) ≤ V log V`. -/
theorem sum_vonMangoldt_le (V : ℕ) : ∑ e ∈ Ioc 0 V, Λ e ≤ V * Real.log V := by
  calc ∑ e ∈ Ioc 0 V, Λ e ≤ ∑ _e ∈ Ioc 0 V, Real.log V := by
        refine sum_le_sum fun e he ↦ vonMangoldt_le_log.trans ?_
        have he' := mem_Ioc.1 he
        exact Real.log_le_log (by exact_mod_cast he'.1) (by exact_mod_cast he'.2)
    _ = V * Real.log V := by rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.sub_zero]

end ElliottHalberstam
end

section
open Finset Real ArithmeticFunction

namespace ElliottHalberstam

theorem card_class_le_real (n : ℕ) {q : ℕ} (a : ZMod q) :
    (#{m ∈ Ioc 0 n | ((m : ℕ) : ZMod q) = a} : ℝ) ≤ (n : ℝ) / q + 1 := by
  have h : (#{m ∈ Ioc 0 n | ((m : ℕ) : ZMod q) = a} : ℝ) ≤ ((n / q : ℕ) : ℝ) + 1 := by
    exact_mod_cast card_class_le n a
  exact h.trans (by gcongr; exact Nat.cast_div_le)

end ElliottHalberstam
end

open Finset ArithmeticFunction
open ElliottHalberstam
theorem solution {x : ℝ} (hx : 2 < x) {q : ℕ} (hq : 1 ≤ q) :
    EPsi x q ≤ (x / q + 1) * Real.log x + 3 * x * Real.log x / √(q : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  set N : ℕ := ⌊x⌋₊ with hN
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx0.le
  have hN2 : 2 ≤ N := Nat.le_floor (by exact_mod_cast hx.le)
  have hlogN : Real.log (N : ℝ) ≤ Real.log x :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) hNx
  have : NeZero q := ⟨by omega⟩
  have : Nonempty (ZMod q)ˣ := ⟨1⟩
  refine ciSup_le fun a ↦ ?_
  have hpsi0 : 0 ≤ psiMod x q a := sum_nonneg fun _ _ ↦ vonMangoldt_nonneg
  have hψ0 : 0 ≤ Chebyshev.psi x / (q.totient : ℝ) :=
    div_nonneg (sum_nonneg fun _ _ ↦ vonMangoldt_nonneg) (Nat.cast_nonneg _)
  have h1 : psiMod x q a ≤ (x / q + 1) * Real.log x := by
    calc psiMod x q a ≤ ∑ _n ∈ Ioc (0 : ℕ) N with ((_n : ℕ) : ZMod q) = a, Real.log x := by
          refine sum_le_sum fun n hn ↦ vonMangoldt_le_log.trans ?_
          have hn' := mem_Ioc.1 (mem_filter.1 hn).1
          exact (Real.log_le_log (by exact_mod_cast hn'.1) (by exact_mod_cast hn'.2)).trans hlogN
      _ = (#{m ∈ Ioc 0 N | ((m : ℕ) : ZMod q) = (a : ZMod q)} : ℝ) * Real.log x := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ((N : ℝ) / q + 1) * Real.log x :=
          mul_le_mul_of_nonneg_right (card_class_le_real N _) hL.le
      _ ≤ (x / q + 1) * Real.log x := by gcongr
  have h2 : Chebyshev.psi x / (q.totient : ℝ) ≤ 3 * x * Real.log x / √(q : ℝ) := by
    have hψ : Chebyshev.psi x ≤ x * Real.log x := by
      calc Chebyshev.psi x = ∑ e ∈ Ioc 0 N, Λ e := rfl
        _ ≤ N * Real.log N := sum_vonMangoldt_le N
        _ ≤ x * Real.log x := mul_le_mul hNx hlogN (Real.log_natCast_nonneg N) hx0.le
    rw [div_eq_mul_inv]
    calc Chebyshev.psi x * ((q.totient : ℝ))⁻¹ ≤ (x * Real.log x) * (3 / √(q : ℝ)) :=
          mul_le_mul hψ (inv_totient_le hq) (by positivity) (by positivity)
      _ = _ := by ring
  rw [abs_le]
  constructor <;> linarith
