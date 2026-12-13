-- Prove2me | solution 1 for ElliottHalberstam.exists_norm_LSeries_vonMangoldt_logPow_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:17:12.524109+00:00
-- url     : https://prove2.me/submissions/64a26520-6f65-4ccb-9ad9-c868c1385c6f

import Mathlib
import Definitions.hex_e7.hex_cd.Def_EH_LFunctionLowerBounds
import Theorems.hex_f2.hex_c8.Thm_ElliottHalberstam_LSeries_logMul_iterate_leibniz
import Theorems.hex_78.hex_0c.Thm_ElliottHalberstam_exists_bound_of_leibniz

section
open Finset LSeries Filter Topology

open scoped ArithmeticFunction.vonMangoldt

namespace ElliottHalberstam

/-- `(log)^j f` in closed form. -/
theorem logMul_iterate_apply (f : ℕ → ℂ) (j n : ℕ) :
    logMul^[j] f n = ((Real.log n : ℝ) : ℂ) ^ j * f n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', logMul, ih, Complex.natCast_log, pow_succ]; ring

end ElliottHalberstam
end

open Finset LSeries Filter Topology
open scoped ArithmeticFunction.vonMangoldt
open ElliottHalberstam
theorem solution (k : ℕ) :
    ∃ c ≥ (1 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), 1 < s.re →
      ∀ P δ : ℝ, 1 ≤ P → 0 < δ → δ ≤ 1 → δ ≤ ‖LSeries (fun n : ℕ ↦ χ n) s‖ →
      (∀ j ≤ k + 1,
        ‖LSeries (fun n ↦ χ (n : ZMod q) * ((Real.log n : ℝ) : ℂ) ^ j) s‖ ≤ P ^ (j + 1)) →
      ‖LSeries (fun n ↦ χ (n : ZMod q) * (Λ n : ℂ) * ((Real.log n : ℝ) : ℂ) ^ k) s‖
        ≤ c * (P ^ 2 / δ) ^ (k + 1) := by
  obtain ⟨c, hc1, hc⟩ := exists_bound_of_leibniz k
  refine ⟨c, hc1, fun q _ χ s hs P δ hP hδ hδ1 hL hW ↦ ?_⟩
  set g : ℕ → ℂ := fun n : ℕ ↦ χ n with hg
  set f : ℕ → ℂ := (fun n : ℕ ↦ χ n) * (fun n : ℕ ↦ (Λ n : ℂ)) with hf
  have hgabs : abscissaOfAbsConv g ≤ 1 :=
    (DirichletCharacter.absicssaOfAbsConv_eq_one (NeZero.ne q) χ).le
  have hfabs : abscissaOfAbsConv f ≤ 1 :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
      DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ (by simpa using hy)
  have h0 : ∀ z : ℂ, 1 < z.re → LSeries (logMul g) z = LSeries f z * LSeries g z := by
    intro z hz
    have hz' : abscissaOfAbsConv g < z.re :=
      lt_of_le_of_lt hgabs (by exact_mod_cast hz)
    have h1 := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hz
    have hne := DirichletCharacter.LSeries_ne_zero_of_one_lt_re χ hz
    rw [LSeries_deriv hz', neg_neg] at h1
    rw [hf, h1, div_mul_cancel₀ _ hne]
  have hI := LSeries_logMul_iterate_leibniz hfabs hgabs h0
  have hWeq : ∀ j, LSeries (logMul^[j] g) s
      = LSeries (fun n ↦ χ (n : ZMod q) * ((Real.log n : ℝ) : ℂ) ^ j) s := fun j ↦
    LSeries_congr (fun {n} _ ↦ by rw [logMul_iterate_apply, hg, mul_comm]) s
  have hAeq : LSeries (logMul^[k] f) s
      = LSeries (fun n ↦ χ (n : ZMod q) * (Λ n : ℂ) * ((Real.log n : ℝ) : ℂ) ^ k) s :=
    LSeries_congr (fun {n} _ ↦ by rw [logMul_iterate_apply, hf, Pi.mul_apply, mul_comm]) s
  rw [← hAeq]
  refine hc (fun i ↦ LSeries (logMul^[i] f) s) (fun j ↦ LSeries (logMul^[j] g) s) P δ hP hδ hδ1
    ?_ (fun j hj ↦ by rw [hWeq j]; exact hW j hj) (fun m _ ↦ hI m s hs)
  simpa [hg] using hL
