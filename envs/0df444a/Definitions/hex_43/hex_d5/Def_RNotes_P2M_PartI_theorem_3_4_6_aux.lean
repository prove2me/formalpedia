-- Prove2me | Definitions.hex_43.hex_d5.Def_RNotes_P2M_PartI_theorem_3_4_6_aux
-- name    : RNotes_P2M_PartI_theorem_3_4_6_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T04:03:04.354707+00:00
-- url     : https://prove2.me/theorems/43d53049-8f15-5647-a948-d47f6b6a43fa
-- title:
--   Lost Notebook formalization support module P2M.PartI.theorem_3_4_6_aux
-- statement:
--   Support module `RNotes.P2M.PartI.theorem_3_4_6_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 5 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.theorem_3_4_6_aux of the rnote repository at 4d5ddaa8.

import Definitions.hex_cc.hex_62.Def_RamanujanLostNotebook_PartI_ch03_ch03Classg__cc6226
import Definitions.hex_5f.hex_18.Def_RamanujanLostNotebook_PartI_ch03_ch03Cubic
import Definitions.hex_aa.hex_c2.Def_RamanujanLostNotebook_PartI_ch03_ch03CubicReal
import Definitions.hex_cd.hex_87.Def_RamanujanLostNotebook_PartI_ch03_ch03SignedRoot
import Definitions.hex_19.hex_3a.Def_RamanujanLostNotebook_PartI_shared_thetaChi
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_73.hex_4c.Def_RNotes_P2M_PartI_cubic_cf_theta_r3
import Definitions.hex_5e.hex_bd.Def_RNotes_P2M_PartI_entry_3_3_1_a_r2
import Definitions.hex_0e.hex_2f.Def_RNotes_P2M_PartI_entry_3_4_1_aux
import Definitions.hex_9d.hex_97.Def_RNotes_P2M_PartI_theorem_2_3_2_aux
import Definitions.hex_a1.hex_cb.Def_RNotes_P2M_PartI_theorem_3_4_5_aux
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Auxiliaries for Theorem 3.4.6 (positive cubic value from g class invariants)
-/
namespace RamanujanLostNotebook.PartI

open RNotes.PartI.Chapter02

noncomputable section

/-- The class invariant `ch03Classg n` is positive for `n > 0`. -/
lemma classg_pos (n : ℚ) (hn : 0 < n) : 0 < ch03Classg n := by
  have hq0 : 0 < Real.exp (-Real.pi * Real.sqrt (n : ℝ)) := Real.exp_pos _
  have hq1 : Real.exp (-Real.pi * Real.sqrt (n : ℝ)) < 1 := by
    rw [Real.exp_lt_one_iff]
    have : 0 < Real.pi * Real.sqrt (n : ℝ) := by positivity
    linarith
  have hq : |Real.exp (-Real.pi * Real.sqrt (n : ℝ))| < 1 := by
    rwa [abs_of_pos hq0]
  have hchi : 0 < RNotes.PartI.Chapter02.chi (-Real.exp (-Real.pi * Real.sqrt (n : ℝ))) :=
    classInv_chi_pos _ (by rwa [abs_neg])
  have htheta : 0 < (thetaChi (-((Real.exp (-Real.pi * Real.sqrt (n : ℝ))) : ℂ))).re := by
    rw [classInv_chi_neg _ hq]
    exact hchi
  unfold ch03Classg
  have h2 : 0 < Real.rpow 2 (-1 / 4 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have he : 0 < Real.exp (Real.pi * Real.sqrt (n : ℝ) / 24) := Real.exp_pos _
  positivity

/-- `chi (-q) = 2^(1/4) * exp(-pi*sqrt n/24) * ch03Classg n`. -/
lemma chi_neg_eq_classg (n : ℚ) (hn : 0 < n) :
    chi (-(Real.exp (-Real.pi * Real.sqrt (n : ℝ)))) =
      Real.rpow 2 (1 / 4 : ℝ) * Real.exp (-(Real.pi * Real.sqrt (n : ℝ) / 24)) *
        ch03Classg n := by
  have h2 : Real.rpow 2 (1 / 4 : ℝ) * Real.rpow 2 (-1 / 4 : ℝ) = 1 := by
    have h := Real.rpow_add (by norm_num : (0:ℝ) < 2) (1 / 4 : ℝ) (-1 / 4 : ℝ)
    rw [show (1 / 4 : ℝ) + (-1 / 4) = 0 by ring, Real.rpow_zero] at h
    exact h.symm
  have he : Real.exp (-(Real.pi * Real.sqrt (n : ℝ) / 24)) *
      Real.exp (Real.pi * Real.sqrt (n : ℝ) / 24) = 1 := by
    rw [← Real.exp_add]
    simp
  have hq0 : 0 < Real.exp (-Real.pi * Real.sqrt (n : ℝ)) := Real.exp_pos _
  have hq1 : Real.exp (-Real.pi * Real.sqrt (n : ℝ)) < 1 := by
    rw [Real.exp_lt_one_iff]
    have : 0 < Real.pi * Real.sqrt (n : ℝ) := by positivity
    linarith
  have hq : |Real.exp (-Real.pi * Real.sqrt (n : ℝ))| < 1 := by
    rwa [abs_of_pos hq0]
  rw [← classInv_chi_neg (Real.exp (-Real.pi * Real.sqrt (n : ℝ))) hq]
  unfold ch03Classg
  rw [show Real.rpow 2 (1 / 4 : ℝ) * Real.exp (-(Real.pi * Real.sqrt (n : ℝ) / 24)) *
      (Real.rpow 2 (-1 / 4 : ℝ) * Real.exp (Real.pi * Real.sqrt (n : ℝ) / 24) *
        (thetaChi (-((Real.exp (-Real.pi * Real.sqrt (n : ℝ))) : ℂ))).re)
      = (Real.rpow 2 (1 / 4 : ℝ) * Real.rpow 2 (-1 / 4 : ℝ)) *
        (Real.exp (-(Real.pi * Real.sqrt (n : ℝ) / 24)) *
          Real.exp (Real.pi * Real.sqrt (n : ℝ) / 24)) *
        (thetaChi (-((Real.exp (-Real.pi * Real.sqrt (n : ℝ))) : ℂ))).re by ring]
  rw [h2, he]
  ring

/-- The e341 relation for the positive cubic value: with `z = g_n^4` and
`v = G(q)`, `4 z^2 v (1+v^3) = 1 - 8 v^3`. -/
lemma t346_relation (n : ℚ) (hn : 0 < n) :
    4 * (ch03Classg n ^ 4) ^ 2 * ch03CubicReal (Real.exp (-Real.pi * Real.sqrt (n : ℝ))) *
        (1 + ch03CubicReal (Real.exp (-Real.pi * Real.sqrt (n : ℝ)))^3) =
      1 - 8 * ch03CubicReal (Real.exp (-Real.pi * Real.sqrt (n : ℝ)))^3 := by
  set q : ℝ := Real.exp (-Real.pi * Real.sqrt (n : ℝ)) with hqdef
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by
    rw [hqdef, Real.exp_lt_one_iff]
    have : 0 < Real.pi * Real.sqrt (n : ℝ) := by positivity
    linarith
  have hqabs : |q| < 1 := by rwa [abs_of_pos hq0]
  set R : ℝ := Real.rpow q (1/3) with hRdef
  have hR0 : 0 < R := Real.rpow_pos_of_pos hq0 _
  have hR1 : R < 1 := by
    rw [hRdef]
    exact Real.rpow_lt_one hq0.le hq1 (by norm_num)
  have hR3 : R^3 = q := by
    rw [hRdef]
    have h := Real.rpow_inv_natCast_pow (x := q) (n := 3) hq0.le (by norm_num)
    simpa [one_div] using h
  have hRa : |R| < 1 := by rwa [abs_of_pos hR0]
  have hRexp : R = Real.exp (-(Real.pi * Real.sqrt (n:ℝ)/3)) := by
    rw [hRdef, hqdef]
    change q ^ (1/3:ℝ) = Real.exp (-(Real.pi * Real.sqrt (n:ℝ)/3))
    rw [Real.rpow_def_of_pos hq0, Real.log_exp]
    congr 1
    ring
  have k := t345_K R hR0.ne' hRa
  have g1 : ch03CubicReal q = (ch03Cubic (R:ℂ)).re := by
    unfold ch03CubicReal
    rw [signed_root_pos hq0, ← hRdef]
  have c1 : qPochR (R^3) (R^6) = chi (-q) := by
    unfold chi
    rw [neg_neg, neg_sq, ← hR3, show (R^3)^2 = R^6 by ring]
  rw [← g1, c1] at k
  have hg := chi_neg_eq_classg n hn
  have h2 : (Real.rpow 2 (1/4:ℝ))^8 = 4 := by
    change ((2:ℝ) ^ (1/4:ℝ))^8 = 4
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have he : (Real.exp (-(Real.pi * Real.sqrt (n:ℝ)/24)))^8 = R := by
    rw [hRexp, ← Real.exp_nat_mul]
    congr 1
    ring
  have hg8 : chi (-q)^8 = 4 * R * (ch03Classg n)^8 := by
    rw [hg, mul_pow, mul_pow, h2, he]
  rw [hg8] at k
  have hmain : 1 - 8 * (ch03CubicReal q)^3 =
      4 * (ch03Classg n)^8 * ch03CubicReal q * (1 + (ch03CubicReal q)^3) := by
    have : R * (1 - 8 * (ch03CubicReal q)^3) =
        R * (4 * (ch03Classg n)^8 * ch03CubicReal q * (1 + (ch03CubicReal q)^3)) := by
      rw [k]; ring
    exact mul_left_cancel₀ hR0.ne' this
  have : 4 * (ch03Classg n ^ 4) ^ 2 * ch03CubicReal q *
      (1 + (ch03CubicReal q)^3) = 1 - 8 * (ch03CubicReal q)^3 := by
    rw [show (ch03Classg n ^ 4)^2 = (ch03Classg n)^8 by ring]
    rw [← hmain]
  simpa [hqdef] using this

/-- The final algebra of Theorem 3.4.6. -/
lemma t346_alg {z v p : ℝ} (hz : 0 < z) (hv : 0 < v)
    (hp : p = z - 1 / z)
    (hr : 4 * z ^ 2 * v * (1 + v ^ 3) = 1 - 8 * v ^ 3) :
    Real.sqrt ((Real.sqrt (p ^ 2 + 1) - p) / (Real.sqrt (p ^ 2 + 4) + p)) *
      (Real.sqrt ((p ^ 2 + 4 + Real.sqrt ((p ^ 2 + 1) * (p ^ 2 + 4))) / 2) -
       Real.sqrt ((p ^ 2 + 2 + Real.sqrt ((p ^ 2 + 1) * (p ^ 2 + 4))) / 2)) = v := by
  have hv2 : v < 1 / 2 := by
    by_contra h
    have h' : (1 / 2 : ℝ) ≤ v := not_lt.mp h
    have h1 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1 / 2) h' 3
    have hpos : 0 < 4 * z ^ 2 * v * (1 + v ^ 3) := by positivity
    rw [hr] at hpos
    linarith
  have hw : 0 < 1 - 2 * v := by linarith
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 4 * v * (1 + v ^ 3) := ⟨_, rfl⟩
  have hX0 : 0 < X := by rw [hX]; positivity
  have hzX : z ^ 2 * X = 1 - 8 * v ^ 3 := by
    rw [hX, ← hr]; ring
  have hW0 : 0 < 1 - 8 * v ^ 3 := by
    rw [← hzX]; positivity
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = z * X := ⟨_, rfl⟩
  have hY0 : 0 < Y := by rw [hY]; exact mul_pos hz hX0
  have hYne : Y ≠ 0 := hY0.ne'
  have hY2 : Y ^ 2 = (1 - 8 * v ^ 3) * X := by
    rw [hY, ← hzX]; ring
  have hpm : p * Y = 1 - 8 * v ^ 3 - X := by
    have h1 : 1 / z * z = 1 := one_div_mul_cancel hz.ne'
    rw [hp, hY, ← hzX]
    linear_combination (-X) * h1
  have hpY : p = (1 - 8 * v ^ 3 - X) / Y := (eq_div_iff hYne).mpr hpm
  obtain ⟨f, hf⟩ : ∃ f : ℝ,
      f = 4 * v ^ 4 + 4 * v ^ 3 + 6 * v ^ 2 - 2 * v + 1 := ⟨_, rfl⟩
  have hf0 : 0 < f := by
    rw [hf]
    nlinarith [sq_nonneg (v - 1), pow_pos hv 2, pow_pos hv 3, pow_pos hv 4]
  have hfsq : (1 - 8 * v ^ 3 - X) ^ 2 + (1 - 8 * v ^ 3) * X = f ^ 2 := by
    rw [hf, hX]; ring
  have hp4 : p ^ 2 + 4 = ((1 - 8 * v ^ 3 + X) / Y) ^ 2 := by
    rw [div_pow, eq_div_iff (pow_ne_zero 2 hYne)]
    linear_combination (p * Y + (1 - 8 * v ^ 3 - X)) * hpm + 4 * hY2
  have hp1 : p ^ 2 + 1 = (f / Y) ^ 2 := by
    rw [div_pow, eq_div_iff (pow_ne_zero 2 hYne)]
    linear_combination (p * Y + (1 - 8 * v ^ 3 - X)) * hpm + hY2 + hfsq
  have hB : Real.sqrt (p ^ 2 + 4) = (1 - 8 * v ^ 3 + X) / Y := by
    rw [hp4]
    exact Real.sqrt_sq (div_pos (add_pos hW0 hX0) hY0).le
  have hA : Real.sqrt (p ^ 2 + 1) = f / Y := by
    rw [hp1]
    exact Real.sqrt_sq (div_pos hf0 hY0).le
  have hC : Real.sqrt ((p ^ 2 + 1) * (p ^ 2 + 4)) =
      f / Y * ((1 - 8 * v ^ 3 + X) / Y) := by
    rw [Real.sqrt_mul (by positivity : (0:ℝ) ≤ p ^ 2 + 1) (p ^ 2 + 4), hA, hB]
  have hD : 0 < v * (1 + v) * (1 - 2 * v) :=
    mul_pos (mul_pos hv (by linarith)) hw
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt (v * (1 + v) * (1 - 2 * v)) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; exact Real.sqrt_pos.mpr hD
  have hs2 : s ^ 2 = v * (1 + v) * (1 - 2 * v) := by
    rw [hs]; exact Real.sq_sqrt hD.le
  have h4D : (2:ℝ) ^ 2 * (v * (1 + v) * (1 - 2 * v)) ≠ 0 :=
    mul_ne_zero (by norm_num) hD.ne'
  have hR : (Real.sqrt (p ^ 2 + 1) - p) / (Real.sqrt (p ^ 2 + 4) + p) =
      (v * (v + 1) / s) ^ 2 := by
    have e1 : f / Y - p = (f - (1 - 8 * v ^ 3 - X)) / Y := by
      rw [hpY]; ring
    have e2 : (1 - 8 * v ^ 3 + X) / Y + p = (2 * (1 - 8 * v ^ 3)) / Y := by
      rw [hpY]; ring
    rw [hA, hB, e1, e2, div_div_div_cancel_right₀ hYne, div_pow, hs2,
      div_eq_div_iff (mul_pos two_pos hW0).ne' hD.ne', hf, hX]
    ring
  have hU1 : (p ^ 2 + 4 + Real.sqrt ((p ^ 2 + 1) * (p ^ 2 + 4))) / 2 =
      ((1 + 2 * v - 2 * v ^ 2) / (2 * s)) ^ 2 := by
    have e : (((1 - 8 * v ^ 3 + X) / Y) ^ 2 +
        f / Y * ((1 - 8 * v ^ 3 + X) / Y)) / 2 =
        ((1 - 8 * v ^ 3 + X) * (1 - 8 * v ^ 3 + X + f)) / (2 * Y ^ 2) := by
      ring
    have hden : 2 * ((1 - 8 * v ^ 3) * X) ≠ 0 :=
      (mul_pos two_pos (mul_pos hW0 hX0)).ne'
    rw [hC, hp4, e, hY2, div_pow, mul_pow, hs2, div_eq_div_iff hden h4D, hf, hX]
    ring
  have hU2 : (p ^ 2 + 2 + Real.sqrt ((p ^ 2 + 1) * (p ^ 2 + 4))) / 2 =
      ((2 * v ^ 2 + 1) / (2 * s)) ^ 2 := by
    have e : (p ^ 2 + 2 + Real.sqrt ((p ^ 2 + 1) * (p ^ 2 + 4))) / 2 =
        (p ^ 2 + 4 + Real.sqrt ((p ^ 2 + 1) * (p ^ 2 + 4))) / 2 - 1 := by ring
    have h1 : ((1 + 2 * v - 2 * v ^ 2) / (2 * s)) ^ 2 =
        (1 + 2 * v - 2 * v ^ 2) ^ 2 / (2 ^ 2 * (v * (1 + v) * (1 - 2 * v))) := by
      rw [div_pow, mul_pow, hs2]
    have h2 : ((2 * v ^ 2 + 1) / (2 * s)) ^ 2 =
        (2 * v ^ 2 + 1) ^ 2 / (2 ^ 2 * (v * (1 + v) * (1 - 2 * v))) := by
      rw [div_pow, mul_pow, hs2]
    rw [e, hU1, h1, h2, eq_div_iff h4D, sub_mul, div_mul_cancel₀ _ h4D]
    ring
  have hE0 : 0 < 1 + 2 * v - 2 * v ^ 2 := by nlinarith [mul_pos hv hw]
  have h2s : 0 < 2 * s := mul_pos two_pos hs0
  have n1 : 0 ≤ v * (v + 1) / s := by positivity
  have n2 : 0 ≤ (1 + 2 * v - 2 * v ^ 2) / (2 * s) := (div_pos hE0 h2s).le
  have n3 : 0 ≤ (2 * v ^ 2 + 1) / (2 * s) := by positivity
  rw [hR, hU1, hU2, Real.sqrt_sq n1, Real.sqrt_sq n2, Real.sqrt_sq n3]
  have e : v * (v + 1) / s *
      ((1 + 2 * v - 2 * v ^ 2) / (2 * s) - (2 * v ^ 2 + 1) / (2 * s)) =
      (v * (v + 1) * (2 * v - 4 * v ^ 2)) / (2 * s ^ 2) := by ring
  rw [e, hs2, div_eq_iff (mul_pos two_pos hD).ne']
  ring

/-- Main equality of Theorem 3.4.6, in the form of the node's last conjunct. -/
lemma t346_main (n : ℚ) (hn : 0 < n) {p : ℝ}
    (hp : p = ch03Classg n ^ 4 - 1 / ch03Classg n ^ 4) :
    ch03CubicReal (Real.exp (-Real.pi * Real.sqrt (n : ℝ))) =
      Real.sqrt ((Real.sqrt (p ^ 2 + 1) - p) / (Real.sqrt (p ^ 2 + 4) + p)) *
      (Real.sqrt ((p ^ 2 + 4 + Real.sqrt ((p ^ 2 + 1) * (p ^ 2 + 4))) / 2) -
       Real.sqrt ((p ^ 2 + 2 + Real.sqrt ((p ^ 2 + 1) * (p ^ 2 + 4))) / 2)) := by
  have hgpos := classg_pos n hn
  have hq0 : 0 < Real.exp (-Real.pi * Real.sqrt (n : ℝ)) := Real.exp_pos _
  have hq1 : Real.exp (-Real.pi * Real.sqrt (n : ℝ)) < 1 := by
    rw [Real.exp_lt_one_iff]
    have : 0 < Real.pi * Real.sqrt (n : ℝ) := by positivity
    linarith
  have hv : 0 < ch03CubicReal (Real.exp (-Real.pi * Real.sqrt (n : ℝ))) :=
    (cubic_product_real_signs hq0 hq1).1
  have hr := t346_relation n hn
  exact (t346_alg (pow_pos hgpos 4) hv hp hr).symm

end

end RamanujanLostNotebook.PartI


