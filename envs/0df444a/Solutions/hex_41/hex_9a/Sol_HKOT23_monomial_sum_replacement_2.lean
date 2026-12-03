-- Prove2me | solution 2 for HKOT23.monomial_sum_replacement
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:04:58.086927+00:00
-- url     : https://prove2.me/submissions/6eade1e7-1323-4442-9792-71df229a9830

import Mathlib
import Theorems.hex_4e.hex_df.Thm_HKOT23_product_moment_replacement
section
set_option autoImplicit false

namespace HKOT23



/-- Uniform per-factor error gives the linear error loss in Eq. (107). -/
theorem product_moment_replacement_uniform {I : Type*} (s : Finset I)
    (f g : I → ℂ) (η : ℝ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) (hg : ∀ i ∈ s, ‖g i‖ ≤ 1)
    (herror : ∀ i ∈ s, ‖f i-g i‖ ≤ η) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ s.card*η := by
  calc
    _ ≤ ∑ i ∈ s, ‖f i-g i‖ := product_moment_replacement s f g hf hg
    _ ≤ ∑ _i ∈ s, η := Finset.sum_le_sum herror
    _ = _ := by simp



end HKOT23

end
set_option autoImplicit false
namespace HKOT23
end HKOT23
open HKOT23

theorem solution {I J : Type*} (s : Finset I) (t : Finset J)
    (c : I → ℂ) (f g : I → J → ℂ) (η : ℝ)
    (hc : ∀ i ∈ s, ‖c i‖ ≤ 1)
    (hf : ∀ i ∈ s, ∀ j ∈ t, ‖f i j‖ ≤ 1)
    (hg : ∀ i ∈ s, ∀ j ∈ t, ‖g i j‖ ≤ 1)
    (herror : ∀ i ∈ s, ∀ j ∈ t, ‖f i j-g i j‖ ≤ η) :
    ‖(∑ i ∈ s, c i*∏ j ∈ t, f i j) -
        ∑ i ∈ s, c i*∏ j ∈ t, g i j‖ ≤ s.card*(t.card*η) := by
  classical
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ s, ‖c i*(∏ j ∈ t, f i j)-c i*(∏ j ∈ t, g i j)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _i ∈ s, t.card*η := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← mul_sub, norm_mul]
      calc
        _ ≤ 1*‖(∏ j ∈ t, f i j)-(∏ j ∈ t, g i j)‖ :=
          mul_le_mul_of_nonneg_right (hc i hi) (norm_nonneg _)
        _ ≤ t.card*η := by
          simpa only [one_mul] using
            HKOT23.product_moment_replacement_uniform t (f i) (g i) η
              (hf i hi) (hg i hi) (herror i hi)
    _ = _ := by simp
