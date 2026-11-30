-- Prove2me | solution 1 for LefebvreVariations.li_coefficients_pos_lt_ten
-- status  : ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-11-29T12:17:26.386921+00:00
-- url     : https://prove2.me/submissions/ba2ce279-1541-41bd-82cb-2b6749ed490d

import Mathlib
import Theorems.hex_24.hex_a4.Thm_BroughanRH_liPositive
theorem solution :
    let xi (s : ℂ) : ℂ := (1 + s * (s - 1) * completedRiemannZeta₀ s) / 2
    ∀ n : ℕ, n < 10 →
      0 < ((iteratedDeriv (n + 1) (fun s : ℂ => s ^ n * Complex.log (xi s)) 1) /
        (n.factorial : ℂ)).re := fun n _ => BroughanRH.liPositive n
