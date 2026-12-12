-- Prove2me | solution 1 for SpectralSidonCore.sym2_even_parity_injectivity_threshold
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:07:37.155841+00:00
-- url     : https://prove2.me/submissions/e59fa2c2-c4bd-458e-8caf-d367047e6484

import Definitions.hex_7e.hex_15.Def_SpectralSidonCore_811SFS

open SpectralSidonCore

theorem solution
    (N s1 s2 u s1' s2' u' : Int)
    (hX : N ≤ s1 - s2) (hX' : N ≤ s1' - s2')
    (hu0 : 0 ≤ u) (hu1 : u * u ≤ N)
    (hu0' : 0 ≤ u') (hu1' : u' * u' ≤ N)
    (htr : s1 + s2 = s1' + s2')
    (hdisc : (s1 - s2) * (s1 - s2) + (2 * u) * (2 * u) = (s1' - s2') * (s1' - s2') + (2 * u') * (2 * u')) :
    s1 = s1' ∧ s2 = s2' ∧ u = u' := by
  have hsq4 : ∀ z : Int, (2 * z) * (2 * z) = 4 * (z * z) := by
    intro z
    have h4 : (2 : Int) * 2 = 4 := rfl
    calc (2 * z) * (2 * z) = (2 * 2) * (z * z) := by
          simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      _ = 4 * (z * z) := by rw [h4]
  have h4u : (2 * u) * (2 * u) = 4 * (u * u) := hsq4 u
  have h4u' : (2 * u') * (2 * u') = 4 * (u' * u') := hsq4 u'
  have h2u0 : 0 ≤ u * u := Int.mul_nonneg hu0 hu0
  have h2u0' : 0 ≤ u' * u' := Int.mul_nonneg hu0' hu0'
  -- Equal trace forces identical parity: (s1' - s2') - (s1 - s2) = 2 * (s1' - s1)
  have hpar : (s1' - s2') - (s1 - s2) = 2 * (s1' - s1) := by omega
  have hXeq : s1 - s2 = s1' - s2' := by
    by_cases hlt : s1 - s2 < s1' - s2'
    · have hge : s1 - s2 + 2 ≤ s1' - s2' := by omega
      have hsq : (s1 - s2 + 2) * (s1 - s2 + 2) ≤ (s1' - s2') * (s1' - s2') :=
        Int.mul_le_mul hge hge (by omega) (by omega)
      have hexp : (s1 - s2 + 2) * (s1 - s2 + 2) = (s1 - s2) * (s1 - s2) + 4 * (s1 - s2) + 4 := by
        simp only [Int.add_mul, Int.mul_add]
        omega
      omega
    · by_cases hgt : s1' - s2' < s1 - s2
      · have hge : s1' - s2' + 2 ≤ s1 - s2 := by omega
        have hsq : (s1' - s2' + 2) * (s1' - s2' + 2) ≤ (s1 - s2) * (s1 - s2) :=
          Int.mul_le_mul hge hge (by omega) (by omega)
        have hexp : (s1' - s2' + 2) * (s1' - s2' + 2) = (s1' - s2') * (s1' - s2') + 4 * (s1' - s2') + 4 := by
          simp only [Int.add_mul, Int.mul_add]
          omega
        omega
      · omega
  rw [hXeq] at hdisc
  have hu_sq : u * u = u' * u' := by omega
  have hueq : u = u' := by
    have hfac : (u - u') * (u + u') = 0 := by
      simp only [Int.sub_mul, Int.mul_add]
      have hc : u * u' = u' * u := Int.mul_comm u u'
      omega
    rcases Int.mul_eq_zero.mp hfac with h1 | h2 <;> omega
  exact ⟨by omega, by omega, hueq⟩
