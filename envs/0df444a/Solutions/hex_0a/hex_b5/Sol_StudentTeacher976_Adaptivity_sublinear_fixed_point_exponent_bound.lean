-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.sublinear_fixed_point_exponent_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T06:08:57.021213+00:00
-- url     : https://prove2.me/submissions/1bcf4d21-5392-4cce-8fd9-05745d80eaf0

import Definitions.hex_f7.hex_bc.Def_StudentTeacher976_Adaptivity_InputConversion
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.FixedPointExponentBound

/-- Quantitative form of AppendixA's size-gap estimate at an actual positive zero. -/
theorem bound (g : ℕ→ℕ) (ε : ℝ) (hε : 0<ε)
    (hbound : ∀s : ℕ,0<s → (g s : ℝ)≤(s : ℝ)^(1-ε))
    (n k : ℕ) (hn : 0<n) (hk : 0<k) (hfix : k=g (n*k)) :
    (k : ℝ)≤(n : ℝ)^((1-ε)/ε) := by
  have hnR : (0 : ℝ)<n := by exact_mod_cast hn
  have hkR : (0 : ℝ)<k := by exact_mod_cast hk
  have h := hbound (n*k) (Nat.mul_pos hn hk)
  rw [←hfix,Nat.cast_mul,Real.mul_rpow hnR.le hkR.le] at h
  have hpow : (k : ℝ)^ε≤(n : ℝ)^(1-ε) := by
    refine _root_.le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hkR (1-ε))
    calc
      (k : ℝ)^ε*(k : ℝ)^(1-ε)=(k : ℝ) := by
        rw [←Real.rpow_add hkR]
        simp
      _≤(n : ℝ)^(1-ε)*(k : ℝ)^(1-ε) := h
  have he : ε*(1/ε)=1 := by field_simp [ne_of_gt hε]
  calc
    (k : ℝ)=((k : ℝ)^ε)^(1/ε) := by
      rw [←Real.rpow_mul hkR.le,he,Real.rpow_one]
    _≤((n : ℝ)^(1-ε))^(1/ε) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hkR.le ε) hpow (by positivity)
    _=(n : ℝ)^((1-ε)/ε) := by
      rw [←Real.rpow_mul hnR.le]
      simp only [div_eq_mul_inv,one_mul]
end StudentTeacher976.Adaptivity.FixedPointExponentBound
end

section
open StudentTeacher976.Adaptivity
theorem solution (g : ℕ→ℕ) (ε : ℝ) (hε : 0<ε)
    (hbound : ∀s : ℕ,0<s → (g s : ℝ)≤(s : ℝ)^(1-ε))
    (n k : ℕ) (hn : 0<n) (hk : 0<k) (hfix : k=g (n*k)) :
    (k : ℝ)≤(n : ℝ)^((1-ε)/ε) := FixedPointExponentBound.bound g ε hε hbound n k hn hk hfix
end
