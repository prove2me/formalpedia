-- Prove2me | solution 1 for ElliottHalberstam.totient_mul_abs_psiMod_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:19:32.690605+00:00
-- url     : https://prove2.me/submissions/fbbeb542-b6db-4235-9bc3-59a559c0b111

import Mathlib
import Definitions.hex_7c.hex_7d.Def_EH_CharacterExpansion
import Theorems.hex_e8.hex_77.Thm_ElliottHalberstam_totient_mul_psiMod

open Finset ArithmeticFunction
open ElliottHalberstam
theorem solution {q : ℕ} [NeZero q] (x : ℝ) (a : (ZMod q)ˣ) :
    (q.totient : ℝ) * |psiMod x q a - Chebyshev.psi x / (q.totient : ℝ)| ≤
      ‖psiChar x (1 : DirichletCharacter ℂ q) - (Chebyshev.psi x : ℂ)‖ +
        ∑ χ ∈ (univ.erase (1 : DirichletCharacter ℂ q)), ‖psiChar x χ‖ := by
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 (NeZero.pos q)
  have h := totient_mul_psiMod x a
  rw [← add_sum_erase _ _ (mem_univ (1 : DirichletCharacter ℂ q))] at h
  have h1 : (1 : DirichletCharacter ℂ q) (a : ZMod q) = 1 := MulChar.one_apply_coe a
  rw [h1, map_one, one_mul] at h
  have key : (((q.totient : ℝ) * (psiMod x q a - Chebyshev.psi x / (q.totient : ℝ)) : ℝ) : ℂ) =
      (psiChar x (1 : DirichletCharacter ℂ q) - (Chebyshev.psi x : ℂ)) +
        ∑ χ ∈ (univ.erase (1 : DirichletCharacter ℂ q)),
          (starRingEnd ℂ) (χ a) * psiChar x χ := by
    rw [mul_sub, mul_div_cancel₀ _ hφ.ne']
    push_cast
    rw [h]; ring
  have habs : (q.totient : ℝ) * |psiMod x q a - Chebyshev.psi x / (q.totient : ℝ)| =
      ‖(((q.totient : ℝ) * (psiMod x q a - Chebyshev.psi x / (q.totient : ℝ)) : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hφ]
  rw [habs, key]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans ?_))
  refine sum_le_sum fun χ _ ↦ ?_
  rw [norm_mul, RCLike.norm_conj, χ.unit_norm_eq_one a, one_mul]
