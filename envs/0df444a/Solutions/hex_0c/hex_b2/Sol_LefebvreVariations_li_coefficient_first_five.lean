-- Prove2me | solution 1 for LefebvreVariations.li_coefficient_first_five
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T21:55:13.442689+00:00
-- url     : https://prove2.me/submissions/ab9b26d1-ab7e-47e1-93a0-5a5caea15205

import Mathlib
import Theorems.hex_41.hex_18.Thm_LefebvreVariations_li_coefficients_pos_lt_ten

set_option autoImplicit false

namespace LefebvreVariations

theorem li_coefficient_first_five :
    let xi (s : ℂ) : ℂ := (1 + s * (s-1) * completedRiemannZeta₀ s) / 2
    ∀ n : ℕ, n < 5 →
      0 ≤ ((iteratedDeriv (n+1) (fun s : ℂ => s^n * Complex.log (xi s)) 1) / (n.factorial : ℂ)).re := by
  intro xi n hn
  exact le_of_lt (li_coefficients_pos_lt_ten n (lt_of_lt_of_le hn (by norm_num)))

end LefebvreVariations

theorem solution :
    let xi (s : ℂ) : ℂ := (1 + s * (s-1) * completedRiemannZeta₀ s) / 2
    ∀ n : ℕ, n < 5 →
      0 ≤ ((iteratedDeriv (n+1) (fun s : ℂ => s^n * Complex.log (xi s)) 1) / (n.factorial : ℂ)).re :=
  LefebvreVariations.li_coefficient_first_five
