-- Prove2me | solution 1 for ConvexBodyAffineGeometry.loomis_whitney_ellipsoid_ratio_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:52:07.962837+00:00
-- url     : https://prove2.me/submissions/a83eef4b-20e5-4db0-9870-7fb7b2355361

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C
import Theorems.hex_64.hex_71.Thm_ConvexBodyAffineGeometry_hadamard_3x3_schur_deficit
import Theorems.hex_d1.hex_5b.Thm_ConvexBodyAffineGeometry_int_sq_eq_zero_iff
import Theorems.hex_62.hex_c4.Thm_ConvexBodyAffineGeometry_sq_nonneg
import Theorems.hex_ad.hex_b0.Thm_ConvexBodyAffineGeometry_szasz_det_3x3_exact_identity

open ConvexBodyAffineGeometry

theorem solution
    (a b c d e f : Int) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hM12 : 0 < a * b - d ^ 2) (hM13 : 0 < a * c - e ^ 2) (hM23 : 0 < b * c - f ^ 2)
    (hdet : 0 < a * (b * c - f ^ 2) - d * (d * c - f * e) + e * (d * f - b * e)) :
    let M12 := a * b - d ^ 2
    let M13 := a * c - e ^ 2
    let M23 := b * c - f ^ 2
    let detB := a * (b * c - f ^ 2) - d * (d * c - f * e) + e * (d * f - b * e)
    detB ^ 2 = M12 * M13 * M23 ↔ d = 0 ∧ e = 0 ∧ f = 0 := by
  intro M12 M13 M23 detB
  constructor
  · intro hEq
    have hM12p : 0 < M12 := hM12
    have hM13p : 0 < M13 := hM13
    have hM23p : 0 < M23 := hM23
    have hdetp : 0 < detB := hdet
    have hsz := szasz_det_3x3_exact_identity a b c d e f ha hb hc (by omega) (by omega) (by omega) (by omega)
    have h1id : M12 * M13 - a * detB = (a * f - d * e) ^ 2 := hsz.1
    have h2id : M12 * M23 - b * detB = (b * e - d * f) ^ 2 := hsz.2.1
    have h3id : M13 * M23 - c * detB = (c * d - e * f) ^ 2 := hsz.2.2.1
    have h1le : a * detB ≤ M12 * M13 := by have := sq_nonneg (a * f - d * e); omega
    have h2le : b * detB ≤ M12 * M23 := by have := sq_nonneg (b * e - d * f); omega
    have h3le : c * detB ≤ M13 * M23 := by have := sq_nonneg (c * d - e * f); omega
    have hadet : 0 ≤ a * detB := Int.mul_nonneg (by omega) (by omega)
    have hbdet : 0 ≤ b * detB := Int.mul_nonneg (by omega) (by omega)
    have hcdet : 0 ≤ c * detB := Int.mul_nonneg (by omega) (by omega)
    have h12 : (a * detB) * (b * detB) ≤ (M12 * M13) * (M12 * M23) :=
      Int.mul_le_mul h1le h2le hbdet (Int.mul_nonneg (by omega) (by omega))
    have h123 : ((a * detB) * (b * detB)) * (c * detB) ≤ ((M12 * M13) * (M12 * M23)) * (M13 * M23) :=
      Int.mul_le_mul h12 h3le hcdet (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (Int.mul_nonneg (by omega) (by omega)))
    have hlhs : ((a * detB) * (b * detB)) * (c * detB) = (a * b * c) * detB ^ 3 := by grind
    have hrhs : ((M12 * M13) * (M12 * M23)) * (M13 * M23) = (M12 * M13 * M23) ^ 2 := by grind
    rw [hlhs, hrhs, ← hEq] at h123
    have hpow4 : (detB ^ 2) ^ 2 = detB * detB ^ 3 := by grind
    rw [hpow4] at h123
    have hhad := hadamard_3x3_schur_deficit a b c d e f ha hc (by omega)
    have hhad_le : detB ≤ a * b * c := hhad.2
    have hdet3_pos : 0 < detB ^ 3 := by
      have h2 : 0 < detB * detB := Int.mul_pos hdetp hdetp
      have h3 : 0 < detB * (detB * detB) := Int.mul_pos hdetp h2
      have hrew : detB ^ 3 = detB * (detB * detB) := by grind
      omega
    have hdet_eq : detB = a * b * c := by
      by_cases he : detB = a * b * c
      · exact he
      · have hlt : detB < a * b * c := by omega
        have hpos : 0 < (a * b * c - detB) * detB ^ 3 := Int.mul_pos (by omega) hdet3_pos
        have hrew : (a * b * c - detB) * detB ^ 3 = (a * b * c) * detB ^ 3 - detB * detB ^ 3 := by grind
        omega
    have hsum0 : a * c * d ^ 2 + (a * f - d * e) ^ 2 + M12 * e ^ 2 = 0 := by
      have hzero : a * (a * b * c - detB) = 0 := by rw [hdet_eq]; grind
      have hrew : a * (a * b * c - detB) = a * c * d ^ 2 + (a * f - d * e) ^ 2 + M12 * e ^ 2 := hhad.1
      omega
    have hac : 0 < a * c := Int.mul_pos ha hc
    have ht1 : 0 ≤ a * c * d ^ 2 := Int.mul_nonneg (by omega) (sq_nonneg d)
    have ht2 : 0 ≤ (a * f - d * e) ^ 2 := sq_nonneg (a * f - d * e)
    have ht3 : 0 ≤ M12 * e ^ 2 := Int.mul_nonneg (by omega) (sq_nonneg e)
    have hd0 : d = 0 := by
      by_cases h : d = 0
      · exact h
      · have hd2 : 0 < d ^ 2 := by
          have hne : d ^ 2 ≠ 0 := fun h0 => h ((int_sq_eq_zero_iff d).mp h0)
          have := sq_nonneg d
          omega
        have := Int.mul_pos hac hd2
        omega
    have he0 : e = 0 := by
      by_cases h : e = 0
      · exact h
      · have he2 : 0 < e ^ 2 := by
          have hne : e ^ 2 ≠ 0 := fun h0 => h ((int_sq_eq_zero_iff e).mp h0)
          have := sq_nonneg e
          omega
        have := Int.mul_pos hM12p he2
        omega
    have hf0 : f = 0 := by
      have hsq0 : (a * f - d * e) ^ 2 = 0 := by omega
      have hlin0 : a * f - d * e = 0 := (int_sq_eq_zero_iff (a * f - d * e)).mp hsq0
      rw [hd0, he0] at hlin0
      by_cases h : f = 0
      · exact h
      · by_cases hp : 0 < f
        · have := Int.mul_pos ha hp; omega
        · have := Int.mul_pos ha (by omega : 0 < -f)
          have : a * (-f) = -(a * f) := by grind
          omega
    exact ⟨hd0, he0, hf0⟩
  · intro ⟨hd0, he0, hf0⟩
    have hM12' : M12 = a * b := by change a * b - d ^ 2 = a * b; rw [hd0]; grind
    have hM13' : M13 = a * c := by change a * c - e ^ 2 = a * c; rw [he0]; grind
    have hM23' : M23 = b * c := by change b * c - f ^ 2 = b * c; rw [hf0]; grind
    have hdet' : detB = a * b * c := by
      change a * (b * c - f ^ 2) - d * (d * c - f * e) + e * (d * f - b * e) = a * b * c
      rw [hd0, he0, hf0]; grind
    rw [hM12', hM13', hM23', hdet']
    grind
