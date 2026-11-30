-- Prove2me | solution 1 for OAI.SharpPlanar.Bernstein0.N1_right.t20_contains_g
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-08T09:45:39.423061+00:00
-- url     : https://prove2.me/submissions/1ce2cabd-8bcd-4d9a-833e-62e506be346b

import Mathlib
import Definitions.hex_27.hex_21.Def_OAIQ098G076
import Definitions.hex_4d.hex_d0.Def_OAIQ098G079
import Definitions.hex_2b.hex_c3.Def_OAIQ098G091
import Definitions.hex_47.hex_81.Def_OAIQ098G382
import Definitions.hex_a9.hex_b6.Def_OAIQ098G411
import Definitions.hex_ea.hex_7e.Def_OAIQ098G656
import Definitions.hex_b5.hex_0f.Def_OAIQ098G753
import Definitions.hex_ec.hex_fd.Def_OAIQ098G777
import Definitions.hex_07.hex_b1.Def_OAIQ098G778
import Definitions.hex_90.hex_42.Def_OAIQ098G1405
import Definitions.hex_b8.hex_9f.Def_OAIQ098G1464
import Definitions.hex_ef.hex_af.Def_OAIQ098G1682
import Definitions.hex_6f.hex_25.Def_OAIQ098G1693
import Theorems.hex_42.hex_39.Thm_OAI_SharpPlanar_CachedData_atomPoint0_contains_g
import Theorems.hex_4e.hex_e2.Thm_OAI_SharpPlanar_CachedData_atomPoint1_contains_g
import Theorems.hex_49.hex_b5.Thm_OAI_SharpPlanar_CachedData_atomPoint2_contains_g
import Theorems.hex_a8.hex_34.Thm_OAI_SharpPlanar_CachedData_atomPoint3_contains_g
import Theorems.hex_23.hex_9e.Thm_OAI_SharpPlanar_CachedData_atomPoint4_contains_g
import Theorems.hex_c5.hex_98.Thm_OAI_SharpPlanar_CachedData_atomPoint5_contains_g
import Theorems.hex_28.hex_26.Thm_OAI_SharpPlanar_CachedData_atomPoint6_contains_g
import Theorems.hex_b1.hex_09.Thm_OAI_SharpPlanar_CachedData_density0_contains_g
import Theorems.hex_68.hex_88.Thm_OAI_SharpPlanar_CachedData_density1_contains_g
import Theorems.hex_0f.hex_de.Thm_OAI_SharpPlanar_CachedData_mpower0_19_contains_g
import Theorems.hex_e7.hex_6e.Thm_OAI_SharpPlanar_CachedData_mpower1_20_contains_g
import Theorems.hex_5b.hex_25.Thm_OAI_SharpPlanar_IntegerBasis_coefficientBox_contains_g
import Theorems.hex_e8.hex_8a.Thm_OAI_SharpPlanar_IntegerBasis_pointLambda_eq_g
import Theorems.hex_f5.hex_3a.Thm_OAI_SharpPlanar_IntegerBasis_pointZ_eq_g
import Theorems.hex_42.hex_df.Thm_OAI_SharpPlanar_IntegerGrid_gridRows_contains_g
import Theorems.hex_d8.hex_b9.Thm_OAI_SharpPlanar_IntegerIntervals_CBox_contains_add_g
import Theorems.hex_c1.hex_84.Thm_OAI_SharpPlanar_IntegerIntervals_CBox_contains_mul_g
import Theorems.hex_2b.hex_eb.Thm_OAI_SharpPlanar_IntegerIntervals_CBox_contains_powBin_g
import Theorems.hex_28.hex_af.Thm_OAI_SharpPlanar_IntegerIntervals_CBox_contains_powFast_g
import Theorems.hex_96.hex_75.Thm_OAI_SharpPlanar_IntegerIntervals_CBox_contains_rat_g
import Theorems.hex_3c.hex_f8.Thm_OAI_SharpPlanar_IntegerIntervals_CBox_contains_scale_g
import Theorems.hex_fe.hex_a4.Thm_OAI_SharpPlanar_IntegerIntervals_RBox_contains_add_g
import Theorems.hex_ce.hex_45.Thm_OAI_SharpPlanar_IntegerIntervals_RBox_contains_scale_g
import Theorems.hex_75.hex_a7.Thm_OAI_SharpPlanar_IntegerIntervals_RBox_neg_contains_g
import Theorems.hex_65.hex_5e.Thm_OAI_SharpPlanar_IntegerIntervals_piI_contains_g
import Theorems.hex_8a.hex_74.Thm_OAI_SharpPlanar_IntegerIntervals_rcast_contains_g
import Theorems.hex_ac.hex_f6.Thm_OAI_SharpPlanar_Numerical_inflate_contains_g
import Theorems.hex_1d.hex_90.Thm_OAI_SharpPlanar_cached_density_rule_contains_g
import Theorems.hex_00.hex_8c.Thm_OAI_SharpPlanar_complexLambda_ofReal_g
import Theorems.hex_c3.hex_79.Thm_OAI_SharpPlanar_complexZ_ofReal_g
import Theorems.hex_ac.hex_a3.Thm_OAI_SharpPlanar_directMoment_rule_error_g
import Theorems.hex_15.hex_8d.Thm_OAI_SharpPlanar_table_range_mass_g
import Theorems.hex_0d.hex_d9.Thm_OAI_SharpPlanar_transformedMoment_rule_error_g

section
-- module Solutions.OAIQ098_PP.PlanarPacking_BasisIntervals
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.IntegerIntervals

lemma zeroBox_contains : zeroBox.Contains 0 := by simp [zeroBox,CBox.Contains,RBox.Contains]
end SharpPlanar.IntegerIntervals

namespace SharpPlanar.IntegerBasis
open IntegerIntervals

lemma kernel0Box_contains {p : PointBox} {t : ℝ} (hp : p.Contains t) {m : ℕ}
    (hm : m < 128) : (kernel0Box p m).Contains
      (lambda t*Complex.exp (Complex.I*Real.pi*z t*m)) := by
  have he := CBox.contains_powFast_g hp.2.2.2.2 9 (4*m) (by omega)
  rw [← Complex.exp_nat_mul] at he
  have hz := CBox.contains_mul_g hp.2.1 he
  unfold kernel0Box
  convert hz using 1
  all_goals try with_reducible_and_instances rfl
  rw [pointLambda_eq_g,pointZ_eq_g]
  congr 2
  push_cast
  ring

end SharpPlanar.IntegerBasis

namespace SharpPlanar.IntegerIntervals

lemma finSum_contains {N : ℕ} {f : Fin N → CBox} {g : Fin N → ℂ}
    (h : ∀ i, (f i).Contains (g i)) : (finSum f).Contains (∑ i, g i) := by
  induction N with
  | zero => simpa [finSum] using zeroBox_contains
  | succ N ih =>
    rw [Fin.sum_univ_succ]
    exact CBox.contains_add_g (h 0) (ih (fun i => h i.succ))

end SharpPlanar.IntegerIntervals

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_MomentRecurrence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Recurrences for the direct and transformed Gaussian moments -/

namespace SharpPlanar
open ComplexConjugate
open IntegerIntervals IntegerBasis
lemma direct_factor_step (m : ℝ) (ell : ℕ) (t : ℂ) :
    complexDirectFactor m 1 (ell+1) t = complexDirectFactor m 1 ell t *
      (Complex.I*Real.pi*t) / ((ell+1:ℕ):ℂ) := by
  unfold complexDirectFactor
  simp only [Complex.ofReal_one,mul_one,pow_succ,Nat.factorial_succ,Nat.cast_mul]
  ring
lemma transformed_factor_step (m : ℝ) (ell : ℕ) (t : ℂ) :
    complexTransformedFactor m 1 (ell+1) t = complexTransformedFactor m 1 ell t *
      (Complex.I*Real.pi*complexZ t) / ((ell+1:ℕ):ℂ) := by
  unfold complexTransformedFactor
  simp only [Complex.ofReal_one,mul_one,pow_succ,Nat.factorial_succ,Nat.cast_mul]
  ring

lemma IntegerIntervals.CBox.conj_contains {a : CBox} {z : ℂ} (ha : a.Contains z) :
    a.conj.Contains (conj z) := ⟨ha.1,RBox.neg_contains_g ha.2⟩
lemma direct_factor_zero_contains {a : CBox} {t : ℝ} {m : ℕ}
    (ha : a.Contains (Complex.exp (-Complex.I*Real.pi*t*m))) :
    a.conj.Contains (complexDirectFactor m 1 0 t) := by
  have hh := CBox.conj_contains ha
  rw [← Complex.exp_conj] at hh
  convert hh using 1
  all_goals try with_reducible_and_instances rfl
  simp only [complexDirectFactor,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,mul_one]
  congr 1
  simp
lemma transformed_factor_zero_contains {a : CBox} {t : ℝ} {m : ℕ}
    (ha : a.Contains (lambda t*Complex.exp (Complex.I*Real.pi*z t*m))) :
    a.Contains (complexTransformedFactor m 1 0 t) := by
  simpa only [complexTransformedFactor,complexZ_ofReal_g,complexLambda_ofReal_g,pow_zero,
    Nat.factorial_zero,Nat.cast_one,div_one,mul_one,Complex.ofReal_natCast] using ha
lemma factor_step_contains {a b : CBox} {w z : ℂ} (ha : a.Contains w)
    (hb : b.Contains z) (ell : ℕ) :
    ((a.mul b).scale 1 (ell+1)).Contains (w*z/((ell+1:ℕ):ℂ)) := by
  have hh := CBox.contains_scale_g (CBox.contains_mul_g ha hb) 1 (ell+1) (by omega)
  convert hh using 1 <;> first | (with_reducible_and_instances rfl) | (push_cast <;> ring)
end SharpPlanar

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_AtomKernels
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite interval certificates for the planar Fourier construction

These rational enclosures certify the numerical bounds in the sharp planar
Fourier construction of OpenAI. All interval endpoints are exact integers.
-/

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid
lemma atomPoints_contains (j : Fin 7) : (atomPoints j).Contains ((j.val:ℝ)/6) := by
  fin_cases j
  · simpa [atomPoints] using atomPoint0_contains_g
  · simpa [atomPoints] using atomPoint1_contains_g
  · simpa [atomPoints] using atomPoint2_contains_g
  · simpa [atomPoints] using atomPoint3_contains_g
  · simpa [atomPoints] using atomPoint4_contains_g
  · simpa [atomPoints] using atomPoint5_contains_g
  · simpa [atomPoints] using atomPoint6_contains_g
lemma atomKernel0_0_eq (j : Fin 7) : atomKernel0_0 j = kernel0Box (atomPoints j) 0 := by
  fin_cases j <;> decide +kernel
lemma atomKernel0_0_contains (j : Fin 7) : (atomKernel0_0 j).Contains
    (complexTransformedFactor 0 1 0 ((j.val:ℝ)/6)) := by
  rw [atomKernel0_0_eq]
  have hh := kernel0Box_contains (atomPoints_contains j) (m:=0) (by decide)
  have h0 := transformed_factor_zero_contains hh
  simpa only [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_ofNat,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using h0
end SharpPlanar.CachedData

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_HighMomentsBase
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Interval enclosures for direct and transformed moments of arbitrary order -/

namespace SharpPlanar
open IntegerIntervals IntegerBasis IntegerGrid Numerical
lemma fullMoment_error (a tr : Bool) {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 100) (ell : ℕ) :
    ‖fullMomentIntegral a tr m ell-fullMomentRule a tr m ell‖ < 1/10^22 := by
  cases tr
  · exact directMoment_rule_error_g _ _ (table_range_mass_g a) hm0 hm1 (by norm_num) ell
  · exact transformedMoment_rule_error_g _ _ (table_range_mass_g a) hm0 hm1 (by norm_num) ell
lemma fullAtomBox_contains (a tr : Bool) {kernel : Fin 7 → CBox} {m : ℝ} {ell : ℕ}
    (hk : ∀ j, (kernel j).Contains (fullFactor tr m ell ((j.val:ℝ)/6))) :
    (tableAtomBox a kernel).Contains (fullMomentAtom a tr m ell) := by
  have hh := finSum_contains (fun j : Fin 7 => CBox.contains_mul_g
    (CBox.contains_scale_g (coefficientBox_contains_g j.val) (if j.val=0 then 1 else 2) 1 (by norm_num)) (hk j))
  have hs := CBox.contains_scale_g hh (if a then 17 else -13) 1000 (by norm_num)
  change (tableAtomBox a kernel).Contains _ at hs
  convert hs using 1
  all_goals try with_reducible_and_instances rfl
  cases a <;> simp [fullMomentAtom,tableConstant]
lemma fullMoment_contains {a tr : Bool} {m : ℝ} {ell : ℕ} {ab rb : CBox}
    (ha : ab.Contains (fullMomentAtom a tr m ell))
    (hr : rb.Contains (fullMomentRule a tr m ell)) (hm0 : 0 ≤ m) (hm1 : m ≤ 100) :
    (inflate (ab.add rb).re).Contains (fullMoment a tr m ell) := by
  apply inflate_contains_g (CBox.contains_add_g ha hr).1
  unfold fullMoment
  have he := (Complex.abs_re_le_norm (fullMomentIntegral a tr m ell-fullMomentRule a tr m ell)).trans_lt
    (fullMoment_error a tr hm0 hm1 ell)
  simpa only [Complex.add_re,Complex.sub_re,add_sub_add_left_eq_sub] using he
lemma fullFactor_step_contains {a b : CBox} {tr : Bool} {m : ℝ} {ell : ℕ} {t : ℝ}
    (ha : a.Contains (fullFactor tr m ell t))
    (hb : b.Contains (Complex.I*Real.pi*(if tr then z t else (t:ℂ)))) :
    ((a.mul b).scale 1 (ell+1)).Contains (fullFactor tr m (ell+1) t) := by
  cases tr
  · change a.Contains (complexDirectFactor m 1 ell t) at ha
    change b.Contains (Complex.I*Real.pi*t) at hb
    change ((a.mul b).scale 1 (ell+1)).Contains (complexDirectFactor m 1 (ell+1) t)
    rw [direct_factor_step]
    exact factor_step_contains ha hb ell
  · change a.Contains (complexTransformedFactor m 1 ell t) at ha
    change b.Contains (Complex.I*Real.pi*z t) at hb
    change ((a.mul b).scale 1 (ell+1)).Contains (complexTransformedFactor m 1 (ell+1) t)
    rw [transformed_factor_step,complexZ_ofReal_g]
    exact factor_step_contains ha hb ell
end SharpPlanar

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_TransformedPowers10
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite interval certificates for the planar Fourier construction

These rational enclosures certify the numerical bounds in the sharp planar
Fourier construction of OpenAI. All interval endpoints are exact integers.
-/

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid IntegerAlpha IntegerCompact
lemma trans0_contains (j : Fin 6) (i k : Fin 16) :
    (trans0 j i k).Contains (Complex.exp (Complex.I*Real.pi*z (quadraturePoint j.val (16*i.val+k.val))*(0:ℕ))) := by
  simpa only [trans0,Nat.cast_zero,mul_zero,Complex.exp_zero,Int.cast_one,one_div,inv_one,Int.cast_zero,zero_div,mul_zero,zero_mul,add_zero] using
    (CBox.contains_rat_g 1 1 0 1 (by norm_num) (by norm_num))
end SharpPlanar.CachedData

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_KernelValues10
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite interval certificates for the planar Fourier construction

These rational enclosures certify the numerical bounds in the sharp planar
Fourier construction of OpenAI. All interval endpoints are exact integers.
-/

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid IntegerAlpha IntegerCompact
lemma kernel0_0_r0_0_eq : ∀ k : Fin 16, kernel0_0Expr 0 0 k = kernel0_0_r0_0 k := by decide +kernel
lemma kernel0_0_r0_1_eq : ∀ k : Fin 16, kernel0_0Expr 0 1 k = kernel0_0_r0_1 k := by decide +kernel
lemma kernel0_0_r0_2_eq : ∀ k : Fin 16, kernel0_0Expr 0 2 k = kernel0_0_r0_2 k := by decide +kernel
lemma kernel0_0_r0_3_eq : ∀ k : Fin 16, kernel0_0Expr 0 3 k = kernel0_0_r0_3 k := by decide +kernel
lemma kernel0_0_r0_4_eq : ∀ k : Fin 16, kernel0_0Expr 0 4 k = kernel0_0_r0_4 k := by decide +kernel
lemma kernel0_0_r0_5_eq : ∀ k : Fin 16, kernel0_0Expr 0 5 k = kernel0_0_r0_5 k := by decide +kernel
lemma kernel0_0_r0_6_eq : ∀ k : Fin 16, kernel0_0Expr 0 6 k = kernel0_0_r0_6 k := by decide +kernel
lemma kernel0_0_r0_7_eq : ∀ k : Fin 16, kernel0_0Expr 0 7 k = kernel0_0_r0_7 k := by decide +kernel
lemma kernel0_0_r0_8_eq : ∀ k : Fin 16, kernel0_0Expr 0 8 k = kernel0_0_r0_8 k := by decide +kernel
lemma kernel0_0_r0_9_eq : ∀ k : Fin 16, kernel0_0Expr 0 9 k = kernel0_0_r0_9 k := by decide +kernel
lemma kernel0_0_r0_10_eq : ∀ k : Fin 16, kernel0_0Expr 0 10 k = kernel0_0_r0_10 k := by decide +kernel
lemma kernel0_0_r0_11_eq : ∀ k : Fin 16, kernel0_0Expr 0 11 k = kernel0_0_r0_11 k := by decide +kernel
lemma kernel0_0_r0_12_eq : ∀ k : Fin 16, kernel0_0Expr 0 12 k = kernel0_0_r0_12 k := by decide +kernel
lemma kernel0_0_r0_13_eq : ∀ k : Fin 16, kernel0_0Expr 0 13 k = kernel0_0_r0_13 k := by decide +kernel
lemma kernel0_0_r0_14_eq : ∀ k : Fin 16, kernel0_0Expr 0 14 k = kernel0_0_r0_14 k := by decide +kernel
lemma kernel0_0_r0_15_eq : ∀ k : Fin 16, kernel0_0Expr 0 15 k = kernel0_0_r0_15 k := by decide +kernel
lemma kernel0_0_r0_eq (i k : Fin 16) : kernel0_0Expr 0 i k = kernel0_0_r0 i k := by
  fin_cases i
  · exact kernel0_0_r0_0_eq k
  · exact kernel0_0_r0_1_eq k
  · exact kernel0_0_r0_2_eq k
  · exact kernel0_0_r0_3_eq k
  · exact kernel0_0_r0_4_eq k
  · exact kernel0_0_r0_5_eq k
  · exact kernel0_0_r0_6_eq k
  · exact kernel0_0_r0_7_eq k
  · exact kernel0_0_r0_8_eq k
  · exact kernel0_0_r0_9_eq k
  · exact kernel0_0_r0_10_eq k
  · exact kernel0_0_r0_11_eq k
  · exact kernel0_0_r0_12_eq k
  · exact kernel0_0_r0_13_eq k
  · exact kernel0_0_r0_14_eq k
  · exact kernel0_0_r0_15_eq k
lemma kernel0_0_r1_0_eq : ∀ k : Fin 16, kernel0_0Expr 1 0 k = kernel0_0_r1_0 k := by decide +kernel
lemma kernel0_0_r1_1_eq : ∀ k : Fin 16, kernel0_0Expr 1 1 k = kernel0_0_r1_1 k := by decide +kernel
lemma kernel0_0_r1_2_eq : ∀ k : Fin 16, kernel0_0Expr 1 2 k = kernel0_0_r1_2 k := by decide +kernel
lemma kernel0_0_r1_3_eq : ∀ k : Fin 16, kernel0_0Expr 1 3 k = kernel0_0_r1_3 k := by decide +kernel
lemma kernel0_0_r1_4_eq : ∀ k : Fin 16, kernel0_0Expr 1 4 k = kernel0_0_r1_4 k := by decide +kernel
lemma kernel0_0_r1_5_eq : ∀ k : Fin 16, kernel0_0Expr 1 5 k = kernel0_0_r1_5 k := by decide +kernel
lemma kernel0_0_r1_6_eq : ∀ k : Fin 16, kernel0_0Expr 1 6 k = kernel0_0_r1_6 k := by decide +kernel
lemma kernel0_0_r1_7_eq : ∀ k : Fin 16, kernel0_0Expr 1 7 k = kernel0_0_r1_7 k := by decide +kernel
lemma kernel0_0_r1_8_eq : ∀ k : Fin 16, kernel0_0Expr 1 8 k = kernel0_0_r1_8 k := by decide +kernel
lemma kernel0_0_r1_9_eq : ∀ k : Fin 16, kernel0_0Expr 1 9 k = kernel0_0_r1_9 k := by decide +kernel
lemma kernel0_0_r1_10_eq : ∀ k : Fin 16, kernel0_0Expr 1 10 k = kernel0_0_r1_10 k := by decide +kernel
lemma kernel0_0_r1_11_eq : ∀ k : Fin 16, kernel0_0Expr 1 11 k = kernel0_0_r1_11 k := by decide +kernel
lemma kernel0_0_r1_12_eq : ∀ k : Fin 16, kernel0_0Expr 1 12 k = kernel0_0_r1_12 k := by decide +kernel
lemma kernel0_0_r1_13_eq : ∀ k : Fin 16, kernel0_0Expr 1 13 k = kernel0_0_r1_13 k := by decide +kernel
lemma kernel0_0_r1_14_eq : ∀ k : Fin 16, kernel0_0Expr 1 14 k = kernel0_0_r1_14 k := by decide +kernel
lemma kernel0_0_r1_15_eq : ∀ k : Fin 16, kernel0_0Expr 1 15 k = kernel0_0_r1_15 k := by decide +kernel
lemma kernel0_0_r1_eq (i k : Fin 16) : kernel0_0Expr 1 i k = kernel0_0_r1 i k := by
  fin_cases i
  · exact kernel0_0_r1_0_eq k
  · exact kernel0_0_r1_1_eq k
  · exact kernel0_0_r1_2_eq k
  · exact kernel0_0_r1_3_eq k
  · exact kernel0_0_r1_4_eq k
  · exact kernel0_0_r1_5_eq k
  · exact kernel0_0_r1_6_eq k
  · exact kernel0_0_r1_7_eq k
  · exact kernel0_0_r1_8_eq k
  · exact kernel0_0_r1_9_eq k
  · exact kernel0_0_r1_10_eq k
  · exact kernel0_0_r1_11_eq k
  · exact kernel0_0_r1_12_eq k
  · exact kernel0_0_r1_13_eq k
  · exact kernel0_0_r1_14_eq k
  · exact kernel0_0_r1_15_eq k
lemma kernel0_0_r2_0_eq : ∀ k : Fin 16, kernel0_0Expr 2 0 k = kernel0_0_r2_0 k := by decide +kernel
lemma kernel0_0_r2_1_eq : ∀ k : Fin 16, kernel0_0Expr 2 1 k = kernel0_0_r2_1 k := by decide +kernel
lemma kernel0_0_r2_2_eq : ∀ k : Fin 16, kernel0_0Expr 2 2 k = kernel0_0_r2_2 k := by decide +kernel
lemma kernel0_0_r2_3_eq : ∀ k : Fin 16, kernel0_0Expr 2 3 k = kernel0_0_r2_3 k := by decide +kernel
lemma kernel0_0_r2_4_eq : ∀ k : Fin 16, kernel0_0Expr 2 4 k = kernel0_0_r2_4 k := by decide +kernel
lemma kernel0_0_r2_5_eq : ∀ k : Fin 16, kernel0_0Expr 2 5 k = kernel0_0_r2_5 k := by decide +kernel
lemma kernel0_0_r2_6_eq : ∀ k : Fin 16, kernel0_0Expr 2 6 k = kernel0_0_r2_6 k := by decide +kernel
lemma kernel0_0_r2_7_eq : ∀ k : Fin 16, kernel0_0Expr 2 7 k = kernel0_0_r2_7 k := by decide +kernel
lemma kernel0_0_r2_8_eq : ∀ k : Fin 16, kernel0_0Expr 2 8 k = kernel0_0_r2_8 k := by decide +kernel
lemma kernel0_0_r2_9_eq : ∀ k : Fin 16, kernel0_0Expr 2 9 k = kernel0_0_r2_9 k := by decide +kernel
lemma kernel0_0_r2_10_eq : ∀ k : Fin 16, kernel0_0Expr 2 10 k = kernel0_0_r2_10 k := by decide +kernel
lemma kernel0_0_r2_11_eq : ∀ k : Fin 16, kernel0_0Expr 2 11 k = kernel0_0_r2_11 k := by decide +kernel
lemma kernel0_0_r2_12_eq : ∀ k : Fin 16, kernel0_0Expr 2 12 k = kernel0_0_r2_12 k := by decide +kernel
lemma kernel0_0_r2_13_eq : ∀ k : Fin 16, kernel0_0Expr 2 13 k = kernel0_0_r2_13 k := by decide +kernel
lemma kernel0_0_r2_14_eq : ∀ k : Fin 16, kernel0_0Expr 2 14 k = kernel0_0_r2_14 k := by decide +kernel
lemma kernel0_0_r2_15_eq : ∀ k : Fin 16, kernel0_0Expr 2 15 k = kernel0_0_r2_15 k := by decide +kernel
lemma kernel0_0_r2_eq (i k : Fin 16) : kernel0_0Expr 2 i k = kernel0_0_r2 i k := by
  fin_cases i
  · exact kernel0_0_r2_0_eq k
  · exact kernel0_0_r2_1_eq k
  · exact kernel0_0_r2_2_eq k
  · exact kernel0_0_r2_3_eq k
  · exact kernel0_0_r2_4_eq k
  · exact kernel0_0_r2_5_eq k
  · exact kernel0_0_r2_6_eq k
  · exact kernel0_0_r2_7_eq k
  · exact kernel0_0_r2_8_eq k
  · exact kernel0_0_r2_9_eq k
  · exact kernel0_0_r2_10_eq k
  · exact kernel0_0_r2_11_eq k
  · exact kernel0_0_r2_12_eq k
  · exact kernel0_0_r2_13_eq k
  · exact kernel0_0_r2_14_eq k
  · exact kernel0_0_r2_15_eq k
lemma kernel0_0_r3_0_eq : ∀ k : Fin 16, kernel0_0Expr 3 0 k = kernel0_0_r3_0 k := by decide +kernel
lemma kernel0_0_r3_1_eq : ∀ k : Fin 16, kernel0_0Expr 3 1 k = kernel0_0_r3_1 k := by decide +kernel
lemma kernel0_0_r3_2_eq : ∀ k : Fin 16, kernel0_0Expr 3 2 k = kernel0_0_r3_2 k := by decide +kernel
lemma kernel0_0_r3_3_eq : ∀ k : Fin 16, kernel0_0Expr 3 3 k = kernel0_0_r3_3 k := by decide +kernel
lemma kernel0_0_r3_4_eq : ∀ k : Fin 16, kernel0_0Expr 3 4 k = kernel0_0_r3_4 k := by decide +kernel
lemma kernel0_0_r3_5_eq : ∀ k : Fin 16, kernel0_0Expr 3 5 k = kernel0_0_r3_5 k := by decide +kernel
lemma kernel0_0_r3_6_eq : ∀ k : Fin 16, kernel0_0Expr 3 6 k = kernel0_0_r3_6 k := by decide +kernel
lemma kernel0_0_r3_7_eq : ∀ k : Fin 16, kernel0_0Expr 3 7 k = kernel0_0_r3_7 k := by decide +kernel
lemma kernel0_0_r3_8_eq : ∀ k : Fin 16, kernel0_0Expr 3 8 k = kernel0_0_r3_8 k := by decide +kernel
lemma kernel0_0_r3_9_eq : ∀ k : Fin 16, kernel0_0Expr 3 9 k = kernel0_0_r3_9 k := by decide +kernel
lemma kernel0_0_r3_10_eq : ∀ k : Fin 16, kernel0_0Expr 3 10 k = kernel0_0_r3_10 k := by decide +kernel
lemma kernel0_0_r3_11_eq : ∀ k : Fin 16, kernel0_0Expr 3 11 k = kernel0_0_r3_11 k := by decide +kernel
lemma kernel0_0_r3_12_eq : ∀ k : Fin 16, kernel0_0Expr 3 12 k = kernel0_0_r3_12 k := by decide +kernel
lemma kernel0_0_r3_13_eq : ∀ k : Fin 16, kernel0_0Expr 3 13 k = kernel0_0_r3_13 k := by decide +kernel
lemma kernel0_0_r3_14_eq : ∀ k : Fin 16, kernel0_0Expr 3 14 k = kernel0_0_r3_14 k := by decide +kernel
lemma kernel0_0_r3_15_eq : ∀ k : Fin 16, kernel0_0Expr 3 15 k = kernel0_0_r3_15 k := by decide +kernel
lemma kernel0_0_r3_eq (i k : Fin 16) : kernel0_0Expr 3 i k = kernel0_0_r3 i k := by
  fin_cases i
  · exact kernel0_0_r3_0_eq k
  · exact kernel0_0_r3_1_eq k
  · exact kernel0_0_r3_2_eq k
  · exact kernel0_0_r3_3_eq k
  · exact kernel0_0_r3_4_eq k
  · exact kernel0_0_r3_5_eq k
  · exact kernel0_0_r3_6_eq k
  · exact kernel0_0_r3_7_eq k
  · exact kernel0_0_r3_8_eq k
  · exact kernel0_0_r3_9_eq k
  · exact kernel0_0_r3_10_eq k
  · exact kernel0_0_r3_11_eq k
  · exact kernel0_0_r3_12_eq k
  · exact kernel0_0_r3_13_eq k
  · exact kernel0_0_r3_14_eq k
  · exact kernel0_0_r3_15_eq k
lemma kernel0_0_r4_0_eq : ∀ k : Fin 16, kernel0_0Expr 4 0 k = kernel0_0_r4_0 k := by decide +kernel
lemma kernel0_0_r4_1_eq : ∀ k : Fin 16, kernel0_0Expr 4 1 k = kernel0_0_r4_1 k := by decide +kernel
lemma kernel0_0_r4_2_eq : ∀ k : Fin 16, kernel0_0Expr 4 2 k = kernel0_0_r4_2 k := by decide +kernel
lemma kernel0_0_r4_3_eq : ∀ k : Fin 16, kernel0_0Expr 4 3 k = kernel0_0_r4_3 k := by decide +kernel
lemma kernel0_0_r4_4_eq : ∀ k : Fin 16, kernel0_0Expr 4 4 k = kernel0_0_r4_4 k := by decide +kernel
lemma kernel0_0_r4_5_eq : ∀ k : Fin 16, kernel0_0Expr 4 5 k = kernel0_0_r4_5 k := by decide +kernel
lemma kernel0_0_r4_6_eq : ∀ k : Fin 16, kernel0_0Expr 4 6 k = kernel0_0_r4_6 k := by decide +kernel
lemma kernel0_0_r4_7_eq : ∀ k : Fin 16, kernel0_0Expr 4 7 k = kernel0_0_r4_7 k := by decide +kernel
lemma kernel0_0_r4_8_eq : ∀ k : Fin 16, kernel0_0Expr 4 8 k = kernel0_0_r4_8 k := by decide +kernel
lemma kernel0_0_r4_9_eq : ∀ k : Fin 16, kernel0_0Expr 4 9 k = kernel0_0_r4_9 k := by decide +kernel
lemma kernel0_0_r4_10_eq : ∀ k : Fin 16, kernel0_0Expr 4 10 k = kernel0_0_r4_10 k := by decide +kernel
lemma kernel0_0_r4_11_eq : ∀ k : Fin 16, kernel0_0Expr 4 11 k = kernel0_0_r4_11 k := by decide +kernel
lemma kernel0_0_r4_12_eq : ∀ k : Fin 16, kernel0_0Expr 4 12 k = kernel0_0_r4_12 k := by decide +kernel
lemma kernel0_0_r4_13_eq : ∀ k : Fin 16, kernel0_0Expr 4 13 k = kernel0_0_r4_13 k := by decide +kernel
lemma kernel0_0_r4_14_eq : ∀ k : Fin 16, kernel0_0Expr 4 14 k = kernel0_0_r4_14 k := by decide +kernel
lemma kernel0_0_r4_15_eq : ∀ k : Fin 16, kernel0_0Expr 4 15 k = kernel0_0_r4_15 k := by decide +kernel
lemma kernel0_0_r4_eq (i k : Fin 16) : kernel0_0Expr 4 i k = kernel0_0_r4 i k := by
  fin_cases i
  · exact kernel0_0_r4_0_eq k
  · exact kernel0_0_r4_1_eq k
  · exact kernel0_0_r4_2_eq k
  · exact kernel0_0_r4_3_eq k
  · exact kernel0_0_r4_4_eq k
  · exact kernel0_0_r4_5_eq k
  · exact kernel0_0_r4_6_eq k
  · exact kernel0_0_r4_7_eq k
  · exact kernel0_0_r4_8_eq k
  · exact kernel0_0_r4_9_eq k
  · exact kernel0_0_r4_10_eq k
  · exact kernel0_0_r4_11_eq k
  · exact kernel0_0_r4_12_eq k
  · exact kernel0_0_r4_13_eq k
  · exact kernel0_0_r4_14_eq k
  · exact kernel0_0_r4_15_eq k
lemma kernel0_0_r5_0_eq : ∀ k : Fin 16, kernel0_0Expr 5 0 k = kernel0_0_r5_0 k := by decide +kernel
lemma kernel0_0_r5_1_eq : ∀ k : Fin 16, kernel0_0Expr 5 1 k = kernel0_0_r5_1 k := by decide +kernel
lemma kernel0_0_r5_2_eq : ∀ k : Fin 16, kernel0_0Expr 5 2 k = kernel0_0_r5_2 k := by decide +kernel
lemma kernel0_0_r5_3_eq : ∀ k : Fin 16, kernel0_0Expr 5 3 k = kernel0_0_r5_3 k := by decide +kernel
lemma kernel0_0_r5_4_eq : ∀ k : Fin 16, kernel0_0Expr 5 4 k = kernel0_0_r5_4 k := by decide +kernel
lemma kernel0_0_r5_5_eq : ∀ k : Fin 16, kernel0_0Expr 5 5 k = kernel0_0_r5_5 k := by decide +kernel
lemma kernel0_0_r5_6_eq : ∀ k : Fin 16, kernel0_0Expr 5 6 k = kernel0_0_r5_6 k := by decide +kernel
lemma kernel0_0_r5_7_eq : ∀ k : Fin 16, kernel0_0Expr 5 7 k = kernel0_0_r5_7 k := by decide +kernel
lemma kernel0_0_r5_8_eq : ∀ k : Fin 16, kernel0_0Expr 5 8 k = kernel0_0_r5_8 k := by decide +kernel
lemma kernel0_0_r5_9_eq : ∀ k : Fin 16, kernel0_0Expr 5 9 k = kernel0_0_r5_9 k := by decide +kernel
lemma kernel0_0_r5_10_eq : ∀ k : Fin 16, kernel0_0Expr 5 10 k = kernel0_0_r5_10 k := by decide +kernel
lemma kernel0_0_r5_11_eq : ∀ k : Fin 16, kernel0_0Expr 5 11 k = kernel0_0_r5_11 k := by decide +kernel
lemma kernel0_0_r5_12_eq : ∀ k : Fin 16, kernel0_0Expr 5 12 k = kernel0_0_r5_12 k := by decide +kernel
lemma kernel0_0_r5_13_eq : ∀ k : Fin 16, kernel0_0Expr 5 13 k = kernel0_0_r5_13 k := by decide +kernel
lemma kernel0_0_r5_14_eq : ∀ k : Fin 16, kernel0_0Expr 5 14 k = kernel0_0_r5_14 k := by decide +kernel
lemma kernel0_0_r5_15_eq : ∀ k : Fin 16, kernel0_0Expr 5 15 k = kernel0_0_r5_15 k := by decide +kernel
lemma kernel0_0_r5_eq (i k : Fin 16) : kernel0_0Expr 5 i k = kernel0_0_r5 i k := by
  fin_cases i
  · exact kernel0_0_r5_0_eq k
  · exact kernel0_0_r5_1_eq k
  · exact kernel0_0_r5_2_eq k
  · exact kernel0_0_r5_3_eq k
  · exact kernel0_0_r5_4_eq k
  · exact kernel0_0_r5_5_eq k
  · exact kernel0_0_r5_6_eq k
  · exact kernel0_0_r5_7_eq k
  · exact kernel0_0_r5_8_eq k
  · exact kernel0_0_r5_9_eq k
  · exact kernel0_0_r5_10_eq k
  · exact kernel0_0_r5_11_eq k
  · exact kernel0_0_r5_12_eq k
  · exact kernel0_0_r5_13_eq k
  · exact kernel0_0_r5_14_eq k
  · exact kernel0_0_r5_15_eq k
lemma kernel0_0_eq (j : Fin 6) (i k : Fin 16) : kernel0_0Expr j i k = kernel0_0 j i k := by
  fin_cases j
  · exact kernel0_0_r0_eq i k
  · exact kernel0_0_r1_eq i k
  · exact kernel0_0_r2_eq i k
  · exact kernel0_0_r3_eq i k
  · exact kernel0_0_r4_eq i k
  · exact kernel0_0_r5_eq i k
lemma kernel0_0_contains (j : Fin 6) (i k : Fin 16) :
    (kernel0_0 j i k).Contains (lambda (quadraturePoint j.val (16*i.val+k.val))*
      Complex.exp (Complex.I*Real.pi*z (quadraturePoint j.val (16*i.val+k.val))*(0:ℕ))*
      (if false then Complex.I*Real.pi*z (quadraturePoint j.val (16*i.val+k.val)) else 1)) := by
  rw [← kernel0_0_eq]
  unfold kernel0_0Expr
  have hl := (gridRows_contains_g j i k).2.1
  rw [pointLambda_eq_g] at hl
  have hh := CBox.contains_mul_g hl (trans0_contains j i k)
  simpa only [Bool.false_eq_true,ite_false, if_false,mul_one] using hh
end SharpPlanar.CachedData

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_HighFactorBase
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Interval bounds for the normalized Gaussian moment powers -/

namespace SharpPlanar
open IntegerIntervals IntegerBasis IntegerGrid
lemma momentPower_step (ell : ℕ) (t : ℂ) :
    momentPower (ell+1) t = momentPower ell t * (Complex.I*Real.pi*t)/((ell+1:ℕ):ℂ) := by
  unfold momentPower
  simp only [pow_succ,Nat.factorial_succ,Nat.cast_mul]
  ring
lemma momentPower_step_contains {a b : CBox} {t : ℂ} {ell : ℕ}
    (ha : a.Contains (momentPower ell t)) (hb : b.Contains (Complex.I*Real.pi*t)) :
    ((a.mul b).scale 1 (ell+1)).Contains (momentPower (ell+1) t) := by
  rw [momentPower_step]
  exact factor_step_contains ha hb ell
lemma momentPower_direct_step_contains (j : Fin 6) (i k : Fin 16) :
    (piI.mul (rcast (gridRows j i k).t)).Contains
      (Complex.I*Real.pi*(quadraturePoint j.val (16*i.val+k.val):ℂ)) := by
  exact CBox.contains_mul_g piI_contains_g (rcast_contains_g (gridRows_contains_g j i k).1)
lemma momentPower_direct_contains {a b : CBox} {t : ℝ} {m ell : ℕ}
    (ha : a.Contains (Complex.exp (-Complex.I*Real.pi*t*m)))
    (hb : b.Contains (momentPower ell t)) :
    (a.conj.mul b).Contains (complexDirectFactor m 1 ell t) := by
  have hh := CBox.contains_mul_g (direct_factor_zero_contains ha) hb
  simpa only [complexDirectFactor,Complex.ofReal_one,mul_one,pow_zero,Nat.factorial_zero,
    Nat.cast_one,div_one,momentPower,mul_div_assoc] using hh
lemma momentPower_trans_contains {a b : CBox} {t : ℝ} {m ell : ℕ}
    (ha : a.Contains ((lambda t*Complex.exp (Complex.I*Real.pi*z t*m))*1))
    (hb : b.Contains (momentPower ell (z t))) :
    (a.mul b).Contains (complexTransformedFactor m 1 ell t) := by
  have hh := CBox.contains_mul_g ha hb
  simpa only [complexTransformedFactor,Complex.ofReal_one,complexLambda_ofReal_g,
    complexZ_ofReal_g,mul_one,momentPower,mul_div_assoc,Complex.ofReal_natCast] using hh
end SharpPlanar

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_MomentPowers20
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite interval certificates for the planar Fourier construction

These rational enclosures certify the numerical bounds in the sharp planar
Fourier construction of OpenAI. All interval endpoints are exact integers.
-/

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid
lemma mpower0_20_r0_0_eq : ∀ k : Fin 16, mpower0_20Expr 0 0 k = mpower0_20_r0_0 k := by decide +kernel
lemma mpower0_20_r0_1_eq : ∀ k : Fin 16, mpower0_20Expr 0 1 k = mpower0_20_r0_1 k := by decide +kernel
lemma mpower0_20_r0_2_eq : ∀ k : Fin 16, mpower0_20Expr 0 2 k = mpower0_20_r0_2 k := by decide +kernel
lemma mpower0_20_r0_3_eq : ∀ k : Fin 16, mpower0_20Expr 0 3 k = mpower0_20_r0_3 k := by decide +kernel
lemma mpower0_20_r0_4_eq : ∀ k : Fin 16, mpower0_20Expr 0 4 k = mpower0_20_r0_4 k := by decide +kernel
lemma mpower0_20_r0_5_eq : ∀ k : Fin 16, mpower0_20Expr 0 5 k = mpower0_20_r0_5 k := by decide +kernel
lemma mpower0_20_r0_6_eq : ∀ k : Fin 16, mpower0_20Expr 0 6 k = mpower0_20_r0_6 k := by decide +kernel
lemma mpower0_20_r0_7_eq : ∀ k : Fin 16, mpower0_20Expr 0 7 k = mpower0_20_r0_7 k := by decide +kernel
lemma mpower0_20_r0_8_eq : ∀ k : Fin 16, mpower0_20Expr 0 8 k = mpower0_20_r0_8 k := by decide +kernel
lemma mpower0_20_r0_9_eq : ∀ k : Fin 16, mpower0_20Expr 0 9 k = mpower0_20_r0_9 k := by decide +kernel
lemma mpower0_20_r0_10_eq : ∀ k : Fin 16, mpower0_20Expr 0 10 k = mpower0_20_r0_10 k := by decide +kernel
lemma mpower0_20_r0_11_eq : ∀ k : Fin 16, mpower0_20Expr 0 11 k = mpower0_20_r0_11 k := by decide +kernel
lemma mpower0_20_r0_12_eq : ∀ k : Fin 16, mpower0_20Expr 0 12 k = mpower0_20_r0_12 k := by decide +kernel
lemma mpower0_20_r0_13_eq : ∀ k : Fin 16, mpower0_20Expr 0 13 k = mpower0_20_r0_13 k := by decide +kernel
lemma mpower0_20_r0_14_eq : ∀ k : Fin 16, mpower0_20Expr 0 14 k = mpower0_20_r0_14 k := by decide +kernel
lemma mpower0_20_r0_15_eq : ∀ k : Fin 16, mpower0_20Expr 0 15 k = mpower0_20_r0_15 k := by decide +kernel
lemma mpower0_20_r0_eq (i k : Fin 16) : mpower0_20Expr 0 i k = mpower0_20_r0 i k := by
  fin_cases i
  · exact mpower0_20_r0_0_eq k
  · exact mpower0_20_r0_1_eq k
  · exact mpower0_20_r0_2_eq k
  · exact mpower0_20_r0_3_eq k
  · exact mpower0_20_r0_4_eq k
  · exact mpower0_20_r0_5_eq k
  · exact mpower0_20_r0_6_eq k
  · exact mpower0_20_r0_7_eq k
  · exact mpower0_20_r0_8_eq k
  · exact mpower0_20_r0_9_eq k
  · exact mpower0_20_r0_10_eq k
  · exact mpower0_20_r0_11_eq k
  · exact mpower0_20_r0_12_eq k
  · exact mpower0_20_r0_13_eq k
  · exact mpower0_20_r0_14_eq k
  · exact mpower0_20_r0_15_eq k
lemma mpower0_20_r1_0_eq : ∀ k : Fin 16, mpower0_20Expr 1 0 k = mpower0_20_r1_0 k := by decide +kernel
lemma mpower0_20_r1_1_eq : ∀ k : Fin 16, mpower0_20Expr 1 1 k = mpower0_20_r1_1 k := by decide +kernel
lemma mpower0_20_r1_2_eq : ∀ k : Fin 16, mpower0_20Expr 1 2 k = mpower0_20_r1_2 k := by decide +kernel
lemma mpower0_20_r1_3_eq : ∀ k : Fin 16, mpower0_20Expr 1 3 k = mpower0_20_r1_3 k := by decide +kernel
lemma mpower0_20_r1_4_eq : ∀ k : Fin 16, mpower0_20Expr 1 4 k = mpower0_20_r1_4 k := by decide +kernel
lemma mpower0_20_r1_5_eq : ∀ k : Fin 16, mpower0_20Expr 1 5 k = mpower0_20_r1_5 k := by decide +kernel
lemma mpower0_20_r1_6_eq : ∀ k : Fin 16, mpower0_20Expr 1 6 k = mpower0_20_r1_6 k := by decide +kernel
lemma mpower0_20_r1_7_eq : ∀ k : Fin 16, mpower0_20Expr 1 7 k = mpower0_20_r1_7 k := by decide +kernel
lemma mpower0_20_r1_8_eq : ∀ k : Fin 16, mpower0_20Expr 1 8 k = mpower0_20_r1_8 k := by decide +kernel
lemma mpower0_20_r1_9_eq : ∀ k : Fin 16, mpower0_20Expr 1 9 k = mpower0_20_r1_9 k := by decide +kernel
lemma mpower0_20_r1_10_eq : ∀ k : Fin 16, mpower0_20Expr 1 10 k = mpower0_20_r1_10 k := by decide +kernel
lemma mpower0_20_r1_11_eq : ∀ k : Fin 16, mpower0_20Expr 1 11 k = mpower0_20_r1_11 k := by decide +kernel
lemma mpower0_20_r1_12_eq : ∀ k : Fin 16, mpower0_20Expr 1 12 k = mpower0_20_r1_12 k := by decide +kernel
lemma mpower0_20_r1_13_eq : ∀ k : Fin 16, mpower0_20Expr 1 13 k = mpower0_20_r1_13 k := by decide +kernel
lemma mpower0_20_r1_14_eq : ∀ k : Fin 16, mpower0_20Expr 1 14 k = mpower0_20_r1_14 k := by decide +kernel
lemma mpower0_20_r1_15_eq : ∀ k : Fin 16, mpower0_20Expr 1 15 k = mpower0_20_r1_15 k := by decide +kernel
lemma mpower0_20_r1_eq (i k : Fin 16) : mpower0_20Expr 1 i k = mpower0_20_r1 i k := by
  fin_cases i
  · exact mpower0_20_r1_0_eq k
  · exact mpower0_20_r1_1_eq k
  · exact mpower0_20_r1_2_eq k
  · exact mpower0_20_r1_3_eq k
  · exact mpower0_20_r1_4_eq k
  · exact mpower0_20_r1_5_eq k
  · exact mpower0_20_r1_6_eq k
  · exact mpower0_20_r1_7_eq k
  · exact mpower0_20_r1_8_eq k
  · exact mpower0_20_r1_9_eq k
  · exact mpower0_20_r1_10_eq k
  · exact mpower0_20_r1_11_eq k
  · exact mpower0_20_r1_12_eq k
  · exact mpower0_20_r1_13_eq k
  · exact mpower0_20_r1_14_eq k
  · exact mpower0_20_r1_15_eq k
lemma mpower0_20_r2_0_eq : ∀ k : Fin 16, mpower0_20Expr 2 0 k = mpower0_20_r2_0 k := by decide +kernel
lemma mpower0_20_r2_1_eq : ∀ k : Fin 16, mpower0_20Expr 2 1 k = mpower0_20_r2_1 k := by decide +kernel
lemma mpower0_20_r2_2_eq : ∀ k : Fin 16, mpower0_20Expr 2 2 k = mpower0_20_r2_2 k := by decide +kernel
lemma mpower0_20_r2_3_eq : ∀ k : Fin 16, mpower0_20Expr 2 3 k = mpower0_20_r2_3 k := by decide +kernel
lemma mpower0_20_r2_4_eq : ∀ k : Fin 16, mpower0_20Expr 2 4 k = mpower0_20_r2_4 k := by decide +kernel
lemma mpower0_20_r2_5_eq : ∀ k : Fin 16, mpower0_20Expr 2 5 k = mpower0_20_r2_5 k := by decide +kernel
lemma mpower0_20_r2_6_eq : ∀ k : Fin 16, mpower0_20Expr 2 6 k = mpower0_20_r2_6 k := by decide +kernel
lemma mpower0_20_r2_7_eq : ∀ k : Fin 16, mpower0_20Expr 2 7 k = mpower0_20_r2_7 k := by decide +kernel
lemma mpower0_20_r2_8_eq : ∀ k : Fin 16, mpower0_20Expr 2 8 k = mpower0_20_r2_8 k := by decide +kernel
lemma mpower0_20_r2_9_eq : ∀ k : Fin 16, mpower0_20Expr 2 9 k = mpower0_20_r2_9 k := by decide +kernel
lemma mpower0_20_r2_10_eq : ∀ k : Fin 16, mpower0_20Expr 2 10 k = mpower0_20_r2_10 k := by decide +kernel
lemma mpower0_20_r2_11_eq : ∀ k : Fin 16, mpower0_20Expr 2 11 k = mpower0_20_r2_11 k := by decide +kernel
lemma mpower0_20_r2_12_eq : ∀ k : Fin 16, mpower0_20Expr 2 12 k = mpower0_20_r2_12 k := by decide +kernel
lemma mpower0_20_r2_13_eq : ∀ k : Fin 16, mpower0_20Expr 2 13 k = mpower0_20_r2_13 k := by decide +kernel
lemma mpower0_20_r2_14_eq : ∀ k : Fin 16, mpower0_20Expr 2 14 k = mpower0_20_r2_14 k := by decide +kernel
lemma mpower0_20_r2_15_eq : ∀ k : Fin 16, mpower0_20Expr 2 15 k = mpower0_20_r2_15 k := by decide +kernel
lemma mpower0_20_r2_eq (i k : Fin 16) : mpower0_20Expr 2 i k = mpower0_20_r2 i k := by
  fin_cases i
  · exact mpower0_20_r2_0_eq k
  · exact mpower0_20_r2_1_eq k
  · exact mpower0_20_r2_2_eq k
  · exact mpower0_20_r2_3_eq k
  · exact mpower0_20_r2_4_eq k
  · exact mpower0_20_r2_5_eq k
  · exact mpower0_20_r2_6_eq k
  · exact mpower0_20_r2_7_eq k
  · exact mpower0_20_r2_8_eq k
  · exact mpower0_20_r2_9_eq k
  · exact mpower0_20_r2_10_eq k
  · exact mpower0_20_r2_11_eq k
  · exact mpower0_20_r2_12_eq k
  · exact mpower0_20_r2_13_eq k
  · exact mpower0_20_r2_14_eq k
  · exact mpower0_20_r2_15_eq k
lemma mpower0_20_r3_0_eq : ∀ k : Fin 16, mpower0_20Expr 3 0 k = mpower0_20_r3_0 k := by decide +kernel
lemma mpower0_20_r3_1_eq : ∀ k : Fin 16, mpower0_20Expr 3 1 k = mpower0_20_r3_1 k := by decide +kernel
lemma mpower0_20_r3_2_eq : ∀ k : Fin 16, mpower0_20Expr 3 2 k = mpower0_20_r3_2 k := by decide +kernel
lemma mpower0_20_r3_3_eq : ∀ k : Fin 16, mpower0_20Expr 3 3 k = mpower0_20_r3_3 k := by decide +kernel
lemma mpower0_20_r3_4_eq : ∀ k : Fin 16, mpower0_20Expr 3 4 k = mpower0_20_r3_4 k := by decide +kernel
lemma mpower0_20_r3_5_eq : ∀ k : Fin 16, mpower0_20Expr 3 5 k = mpower0_20_r3_5 k := by decide +kernel
lemma mpower0_20_r3_6_eq : ∀ k : Fin 16, mpower0_20Expr 3 6 k = mpower0_20_r3_6 k := by decide +kernel
lemma mpower0_20_r3_7_eq : ∀ k : Fin 16, mpower0_20Expr 3 7 k = mpower0_20_r3_7 k := by decide +kernel
lemma mpower0_20_r3_8_eq : ∀ k : Fin 16, mpower0_20Expr 3 8 k = mpower0_20_r3_8 k := by decide +kernel
lemma mpower0_20_r3_9_eq : ∀ k : Fin 16, mpower0_20Expr 3 9 k = mpower0_20_r3_9 k := by decide +kernel
lemma mpower0_20_r3_10_eq : ∀ k : Fin 16, mpower0_20Expr 3 10 k = mpower0_20_r3_10 k := by decide +kernel
lemma mpower0_20_r3_11_eq : ∀ k : Fin 16, mpower0_20Expr 3 11 k = mpower0_20_r3_11 k := by decide +kernel
lemma mpower0_20_r3_12_eq : ∀ k : Fin 16, mpower0_20Expr 3 12 k = mpower0_20_r3_12 k := by decide +kernel
lemma mpower0_20_r3_13_eq : ∀ k : Fin 16, mpower0_20Expr 3 13 k = mpower0_20_r3_13 k := by decide +kernel
lemma mpower0_20_r3_14_eq : ∀ k : Fin 16, mpower0_20Expr 3 14 k = mpower0_20_r3_14 k := by decide +kernel
lemma mpower0_20_r3_15_eq : ∀ k : Fin 16, mpower0_20Expr 3 15 k = mpower0_20_r3_15 k := by decide +kernel
lemma mpower0_20_r3_eq (i k : Fin 16) : mpower0_20Expr 3 i k = mpower0_20_r3 i k := by
  fin_cases i
  · exact mpower0_20_r3_0_eq k
  · exact mpower0_20_r3_1_eq k
  · exact mpower0_20_r3_2_eq k
  · exact mpower0_20_r3_3_eq k
  · exact mpower0_20_r3_4_eq k
  · exact mpower0_20_r3_5_eq k
  · exact mpower0_20_r3_6_eq k
  · exact mpower0_20_r3_7_eq k
  · exact mpower0_20_r3_8_eq k
  · exact mpower0_20_r3_9_eq k
  · exact mpower0_20_r3_10_eq k
  · exact mpower0_20_r3_11_eq k
  · exact mpower0_20_r3_12_eq k
  · exact mpower0_20_r3_13_eq k
  · exact mpower0_20_r3_14_eq k
  · exact mpower0_20_r3_15_eq k
lemma mpower0_20_r4_0_eq : ∀ k : Fin 16, mpower0_20Expr 4 0 k = mpower0_20_r4_0 k := by decide +kernel
lemma mpower0_20_r4_1_eq : ∀ k : Fin 16, mpower0_20Expr 4 1 k = mpower0_20_r4_1 k := by decide +kernel
lemma mpower0_20_r4_2_eq : ∀ k : Fin 16, mpower0_20Expr 4 2 k = mpower0_20_r4_2 k := by decide +kernel
lemma mpower0_20_r4_3_eq : ∀ k : Fin 16, mpower0_20Expr 4 3 k = mpower0_20_r4_3 k := by decide +kernel
lemma mpower0_20_r4_4_eq : ∀ k : Fin 16, mpower0_20Expr 4 4 k = mpower0_20_r4_4 k := by decide +kernel
lemma mpower0_20_r4_5_eq : ∀ k : Fin 16, mpower0_20Expr 4 5 k = mpower0_20_r4_5 k := by decide +kernel
lemma mpower0_20_r4_6_eq : ∀ k : Fin 16, mpower0_20Expr 4 6 k = mpower0_20_r4_6 k := by decide +kernel
lemma mpower0_20_r4_7_eq : ∀ k : Fin 16, mpower0_20Expr 4 7 k = mpower0_20_r4_7 k := by decide +kernel
lemma mpower0_20_r4_8_eq : ∀ k : Fin 16, mpower0_20Expr 4 8 k = mpower0_20_r4_8 k := by decide +kernel
lemma mpower0_20_r4_9_eq : ∀ k : Fin 16, mpower0_20Expr 4 9 k = mpower0_20_r4_9 k := by decide +kernel
lemma mpower0_20_r4_10_eq : ∀ k : Fin 16, mpower0_20Expr 4 10 k = mpower0_20_r4_10 k := by decide +kernel
lemma mpower0_20_r4_11_eq : ∀ k : Fin 16, mpower0_20Expr 4 11 k = mpower0_20_r4_11 k := by decide +kernel
lemma mpower0_20_r4_12_eq : ∀ k : Fin 16, mpower0_20Expr 4 12 k = mpower0_20_r4_12 k := by decide +kernel
lemma mpower0_20_r4_13_eq : ∀ k : Fin 16, mpower0_20Expr 4 13 k = mpower0_20_r4_13 k := by decide +kernel
lemma mpower0_20_r4_14_eq : ∀ k : Fin 16, mpower0_20Expr 4 14 k = mpower0_20_r4_14 k := by decide +kernel
lemma mpower0_20_r4_15_eq : ∀ k : Fin 16, mpower0_20Expr 4 15 k = mpower0_20_r4_15 k := by decide +kernel
lemma mpower0_20_r4_eq (i k : Fin 16) : mpower0_20Expr 4 i k = mpower0_20_r4 i k := by
  fin_cases i
  · exact mpower0_20_r4_0_eq k
  · exact mpower0_20_r4_1_eq k
  · exact mpower0_20_r4_2_eq k
  · exact mpower0_20_r4_3_eq k
  · exact mpower0_20_r4_4_eq k
  · exact mpower0_20_r4_5_eq k
  · exact mpower0_20_r4_6_eq k
  · exact mpower0_20_r4_7_eq k
  · exact mpower0_20_r4_8_eq k
  · exact mpower0_20_r4_9_eq k
  · exact mpower0_20_r4_10_eq k
  · exact mpower0_20_r4_11_eq k
  · exact mpower0_20_r4_12_eq k
  · exact mpower0_20_r4_13_eq k
  · exact mpower0_20_r4_14_eq k
  · exact mpower0_20_r4_15_eq k
lemma mpower0_20_r5_0_eq : ∀ k : Fin 16, mpower0_20Expr 5 0 k = mpower0_20_r5_0 k := by decide +kernel
lemma mpower0_20_r5_1_eq : ∀ k : Fin 16, mpower0_20Expr 5 1 k = mpower0_20_r5_1 k := by decide +kernel
lemma mpower0_20_r5_2_eq : ∀ k : Fin 16, mpower0_20Expr 5 2 k = mpower0_20_r5_2 k := by decide +kernel
lemma mpower0_20_r5_3_eq : ∀ k : Fin 16, mpower0_20Expr 5 3 k = mpower0_20_r5_3 k := by decide +kernel
lemma mpower0_20_r5_4_eq : ∀ k : Fin 16, mpower0_20Expr 5 4 k = mpower0_20_r5_4 k := by decide +kernel
lemma mpower0_20_r5_5_eq : ∀ k : Fin 16, mpower0_20Expr 5 5 k = mpower0_20_r5_5 k := by decide +kernel
lemma mpower0_20_r5_6_eq : ∀ k : Fin 16, mpower0_20Expr 5 6 k = mpower0_20_r5_6 k := by decide +kernel
lemma mpower0_20_r5_7_eq : ∀ k : Fin 16, mpower0_20Expr 5 7 k = mpower0_20_r5_7 k := by decide +kernel
lemma mpower0_20_r5_8_eq : ∀ k : Fin 16, mpower0_20Expr 5 8 k = mpower0_20_r5_8 k := by decide +kernel
lemma mpower0_20_r5_9_eq : ∀ k : Fin 16, mpower0_20Expr 5 9 k = mpower0_20_r5_9 k := by decide +kernel
lemma mpower0_20_r5_10_eq : ∀ k : Fin 16, mpower0_20Expr 5 10 k = mpower0_20_r5_10 k := by decide +kernel
lemma mpower0_20_r5_11_eq : ∀ k : Fin 16, mpower0_20Expr 5 11 k = mpower0_20_r5_11 k := by decide +kernel
lemma mpower0_20_r5_12_eq : ∀ k : Fin 16, mpower0_20Expr 5 12 k = mpower0_20_r5_12 k := by decide +kernel
lemma mpower0_20_r5_13_eq : ∀ k : Fin 16, mpower0_20Expr 5 13 k = mpower0_20_r5_13 k := by decide +kernel
lemma mpower0_20_r5_14_eq : ∀ k : Fin 16, mpower0_20Expr 5 14 k = mpower0_20_r5_14 k := by decide +kernel
lemma mpower0_20_r5_15_eq : ∀ k : Fin 16, mpower0_20Expr 5 15 k = mpower0_20_r5_15 k := by decide +kernel
lemma mpower0_20_r5_eq (i k : Fin 16) : mpower0_20Expr 5 i k = mpower0_20_r5 i k := by
  fin_cases i
  · exact mpower0_20_r5_0_eq k
  · exact mpower0_20_r5_1_eq k
  · exact mpower0_20_r5_2_eq k
  · exact mpower0_20_r5_3_eq k
  · exact mpower0_20_r5_4_eq k
  · exact mpower0_20_r5_5_eq k
  · exact mpower0_20_r5_6_eq k
  · exact mpower0_20_r5_7_eq k
  · exact mpower0_20_r5_8_eq k
  · exact mpower0_20_r5_9_eq k
  · exact mpower0_20_r5_10_eq k
  · exact mpower0_20_r5_11_eq k
  · exact mpower0_20_r5_12_eq k
  · exact mpower0_20_r5_13_eq k
  · exact mpower0_20_r5_14_eq k
  · exact mpower0_20_r5_15_eq k
lemma mpower0_20_eq (j : Fin 6) (i k : Fin 16) : mpower0_20Expr j i k = mpower0_20 j i k := by
  fin_cases j
  · exact mpower0_20_r0_eq i k
  · exact mpower0_20_r1_eq i k
  · exact mpower0_20_r2_eq i k
  · exact mpower0_20_r3_eq i k
  · exact mpower0_20_r4_eq i k
  · exact mpower0_20_r5_eq i k
lemma mpower0_20_contains (j : Fin 6) (i k : Fin 16) :
    (mpower0_20 j i k).Contains (momentPower 20 ((quadraturePoint j.val (16*i.val+k.val)))) := by
  rw [← mpower0_20_eq]
  exact momentPower_step_contains (mpower0_19_contains_g j i k) (momentPower_direct_step_contains j i k)
end SharpPlanar.CachedData

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Powers10
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite interval certificates for the planar Fourier construction

These rational enclosures certify the numerical bounds in the sharp planar
Fourier construction of OpenAI. All interval endpoints are exact integers.
-/

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid IntegerAlpha IntegerCompact
lemma power0_contains (j : Fin 6) (i k : Fin 16) :
    (power0 j i k).Contains (Complex.exp (-Complex.I*Real.pi*quadraturePoint j.val (16*i.val+k.val)*(0:ℕ))) := by
  simpa only [power0,Nat.cast_zero,mul_zero,Complex.exp_zero,Int.cast_one,one_div,inv_one,Int.cast_zero,zero_div,mul_zero,zero_mul,add_zero] using
    (CBox.contains_rat_g 1 1 0 1 (by norm_num) (by norm_num))
end SharpPlanar.CachedData

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_HighRuleBridge
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Gaussian moment bounds at the quadrature nodes and atoms -/

namespace SharpPlanar
open IntegerIntervals IntegerBasis Numerical
lemma momentPower_direct_full {a b : CBox} {t : ℝ} {m ell : ℕ}
    (ha : a.Contains (Complex.exp (-Complex.I*Real.pi*t*m)))
    (hb : b.Contains (momentPower ell t)) :
    (a.conj.mul b).Contains (fullFactor false m ell t) := by
  simpa only [fullFactor,Bool.false_eq_true,ite_false, if_false] using momentPower_direct_contains ha hb
lemma momentPower_trans_full {a b : CBox} {t : ℝ} {m ell : ℕ}
    (ha : a.Contains ((lambda t*Complex.exp (Complex.I*Real.pi*z t*m))*1))
    (hb : b.Contains (momentPower ell (z t))) :
    (a.mul b).Contains (fullFactor true m ell t) := by
  simpa only [fullFactor,ite_true, if_true] using momentPower_trans_contains ha hb
lemma direct_factor_zero_full {a : CBox} {t : ℝ} {m : ℕ}
    (ha : a.Contains (Complex.exp (-Complex.I*Real.pi*t*m))) :
    a.conj.Contains (fullFactor false m 0 t) := by
  simpa only [fullFactor,Bool.false_eq_true,ite_false, if_false] using direct_factor_zero_contains ha
lemma direct_power_bin_contains {p : PointBox} {t : ℝ} (hp : p.Contains t) {n : ℕ}
    (hn : n < 128) : (p.direct.powBin 7 n).Contains
      (Complex.exp (-Complex.I*Real.pi*t*n)) := by
  have he := CBox.contains_powBin_g hp.2.2.2.1 7 n hn
  rw [← Complex.exp_nat_mul] at he
  convert he using 1
  all_goals try with_reducible_and_instances rfl
  congr 1
  ring
lemma fullFactor_step_atom_contains {a : CBox} {tr : Bool} {m : ℝ} {ell : ℕ}
    (j : Fin 7) (ha : a.Contains (fullFactor tr m ell ((j.val:ℝ)/6))) :
    ((a.mul (if tr then piI.mul (CachedData.atomPoints j).z else
      piI.mul (rcast (CachedData.atomPoints j).t))).scale 1 (ell+1)).Contains
      (fullFactor tr m (ell+1) ((j.val:ℝ)/6)) := by
  have hap : a.Contains (fullFactor tr m ell (((j.val:ℝ)/6:ℝ):ℂ)) := by
    simpa only [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_ofNat] using ha
  have hb : (if tr then piI.mul (CachedData.atomPoints j).z else
      piI.mul (rcast (CachedData.atomPoints j).t)).Contains
      (Complex.I*Real.pi*(if tr then z ((j.val:ℝ)/6) else (((j.val:ℝ)/6:ℝ):ℂ))) := by
    cases tr
    · simpa only [Bool.false_eq_true,ite_false, if_false] using
        CBox.contains_mul_g piI_contains_g (rcast_contains_g (CachedData.atomPoints_contains j).1)
    · have hh := (CachedData.atomPoints_contains j).2.2.1
      rw [pointZ_eq_g] at hh
      simpa only [ite_true, if_true] using CBox.contains_mul_g piI_contains_g hh
  simpa only [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_ofNat] using
    fullFactor_step_contains hap hb
end SharpPlanar

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_HighHeaders0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite interval certificates for the planar Fourier construction

These rational enclosures certify the numerical bounds in the sharp planar
Fourier construction of OpenAI. All interval endpoints are exact integers.
-/

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid Numerical
lemma ha0_0_0_eq (j : Fin 7) : ha0_0_0 j = ((atomPoints j).direct.powBin 7 0).conj := by fin_cases j <;> decide +kernel
lemma ha0_0_0_contains (j : Fin 7) : (ha0_0_0 j).Contains (fullFactor false 0 0 ((j.val:ℝ)/6)) := by
  rw [ha0_0_0_eq]
  simpa only [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_ofNat,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using @direct_factor_zero_full ((atomPoints j).direct.powBin 7 0) ((j.val:ℝ)/6) 0 (@direct_power_bin_contains (atomPoints j) ((j.val:ℝ)/6) (atomPoints_contains j) 0 (by norm_num))
lemma ha0_0_1_eq (j : Fin 7) : ha0_0_1 j = ((ha0_0_0 j).mul (piI.mul (rcast (atomPoints j).t))).scale 1 1 := by fin_cases j <;> decide +kernel
lemma ha0_0_1_contains (j : Fin 7) : (ha0_0_1 j).Contains (fullFactor false 0 1 ((j.val:ℝ)/6)) := by
  rw [ha0_0_1_eq]
  simpa only [Bool.false_eq_true,ite_false, if_false,ite_true, if_true,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.reduceAdd,Nat.reduceAdd] using @fullFactor_step_atom_contains (ha0_0_0 j) false 0 0 j (ha0_0_0_contains j)
lemma ha0_0_2_eq (j : Fin 7) : ha0_0_2 j = ((ha0_0_1 j).mul (piI.mul (rcast (atomPoints j).t))).scale 1 2 := by fin_cases j <;> decide +kernel
lemma ha0_0_2_contains (j : Fin 7) : (ha0_0_2 j).Contains (fullFactor false 0 2 ((j.val:ℝ)/6)) := by
  rw [ha0_0_2_eq]
  simpa only [Bool.false_eq_true,ite_false, if_false,ite_true, if_true,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.reduceAdd,Nat.reduceAdd] using @fullFactor_step_atom_contains (ha0_0_1 j) false 0 1 j (ha0_0_1_contains j)
lemma ha0_0_3_eq (j : Fin 7) : ha0_0_3 j = ((ha0_0_2 j).mul (piI.mul (rcast (atomPoints j).t))).scale 1 3 := by fin_cases j <;> decide +kernel
lemma ha0_0_3_contains (j : Fin 7) : (ha0_0_3 j).Contains (fullFactor false 0 3 ((j.val:ℝ)/6)) := by
  rw [ha0_0_3_eq]
  simpa only [Bool.false_eq_true,ite_false, if_false,ite_true, if_true,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.reduceAdd,Nat.reduceAdd] using @fullFactor_step_atom_contains (ha0_0_2 j) false 0 2 j (ha0_0_2_contains j)
lemma ha0_0_4_eq (j : Fin 7) : ha0_0_4 j = ((ha0_0_3 j).mul (piI.mul (rcast (atomPoints j).t))).scale 1 4 := by fin_cases j <;> decide +kernel
lemma ha0_0_4_contains (j : Fin 7) : (ha0_0_4 j).Contains (fullFactor false 0 4 ((j.val:ℝ)/6)) := by
  rw [ha0_0_4_eq]
  simpa only [Bool.false_eq_true,ite_false, if_false,ite_true, if_true,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.reduceAdd,Nat.reduceAdd] using @fullFactor_step_atom_contains (ha0_0_3 j) false 0 3 j (ha0_0_3_contains j)
lemma ha0_0_5_eq (j : Fin 7) : ha0_0_5 j = ((ha0_0_4 j).mul (piI.mul (rcast (atomPoints j).t))).scale 1 5 := by fin_cases j <;> decide +kernel
lemma ha0_0_5_contains (j : Fin 7) : (ha0_0_5 j).Contains (fullFactor false 0 5 ((j.val:ℝ)/6)) := by
  rw [ha0_0_5_eq]
  simpa only [Bool.false_eq_true,ite_false, if_false,ite_true, if_true,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.reduceAdd,Nat.reduceAdd] using @fullFactor_step_atom_contains (ha0_0_4 j) false 0 4 j (ha0_0_4_contains j)
lemma ha0_0_6_eq (j : Fin 7) : ha0_0_6 j = ((ha0_0_5 j).mul (piI.mul (rcast (atomPoints j).t))).scale 1 6 := by fin_cases j <;> decide +kernel
lemma ha0_0_6_contains (j : Fin 7) : (ha0_0_6 j).Contains (fullFactor false 0 6 ((j.val:ℝ)/6)) := by
  rw [ha0_0_6_eq]
  simpa only [Bool.false_eq_true,ite_false, if_false,ite_true, if_true,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.reduceAdd,Nat.reduceAdd] using @fullFactor_step_atom_contains (ha0_0_5 j) false 0 5 j (ha0_0_5_contains j)
lemma ha0_0_7_eq (j : Fin 7) : ha0_0_7 j = ((ha0_0_6 j).mul (piI.mul (rcast (atomPoints j).t))).scale 1 7 := by fin_cases j <;> decide +kernel
lemma ha0_0_7_contains (j : Fin 7) : (ha0_0_7 j).Contains (fullFactor false 0 7 ((j.val:ℝ)/6)) := by
  rw [ha0_0_7_eq]
  simpa only [Bool.false_eq_true,ite_false, if_false,ite_true, if_true,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.reduceAdd,Nat.reduceAdd] using @fullFactor_step_atom_contains (ha0_0_6 j) false 0 6 j (ha0_0_6_contains j)
lemma ha0_0_8_eq (j : Fin 7) : ha0_0_8 j = ((ha0_0_7 j).mul (piI.mul (rcast (atomPoints j).t))).scale 1 8 := by fin_cases j <;> decide +kernel
lemma ha0_0_8_contains (j : Fin 7) : (ha0_0_8 j).Contains (fullFactor false 0 8 ((j.val:ℝ)/6)) := by
  rw [ha0_0_8_eq]
  simpa only [Bool.false_eq_true,ite_false, if_false,ite_true, if_true,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.reduceAdd,Nat.reduceAdd] using @fullFactor_step_atom_contains (ha0_0_7 j) false 0 7 j (ha0_0_7_contains j)
lemma ha0_0_9_eq (j : Fin 7) : ha0_0_9 j = ((ha0_0_8 j).mul (piI.mul (rcast (atomPoints j).t))).scale 1 9 := by fin_cases j <;> decide +kernel
lemma ha0_0_9_contains (j : Fin 7) : (ha0_0_9 j).Contains (fullFactor false 0 9 ((j.val:ℝ)/6)) := by
  rw [ha0_0_9_eq]
  simpa only [Bool.false_eq_true,ite_false, if_false,ite_true, if_true,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.reduceAdd,Nat.reduceAdd] using @fullFactor_step_atom_contains (ha0_0_8 j) false 0 8 j (ha0_0_8_contains j)
lemma ha0_0_10_eq (j : Fin 7) : ha0_0_10 j = ((ha0_0_9 j).mul (piI.mul (rcast (atomPoints j).t))).scale 1 10 := by fin_cases j <;> decide +kernel
lemma ha0_0_10_contains (j : Fin 7) : (ha0_0_10 j).Contains (fullFactor false 0 10 ((j.val:ℝ)/6)) := by
  rw [ha0_0_10_eq]
  simpa only [Bool.false_eq_true,ite_false, if_false,ite_true, if_true,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.reduceAdd,Nat.reduceAdd] using @fullFactor_step_atom_contains (ha0_0_9 j) false 0 9 j (ha0_0_9_contains j)
lemma ha0_0_11_eq (j : Fin 7) : ha0_0_11 j = ((ha0_0_10 j).mul (piI.mul (rcast (atomPoints j).t))).scale 1 11 := by fin_cases j <;> decide +kernel
lemma ha0_0_11_contains (j : Fin 7) : (ha0_0_11 j).Contains (fullFactor false 0 11 ((j.val:ℝ)/6)) := by
  rw [ha0_0_11_eq]
  simpa only [Bool.false_eq_true,ite_false, if_false,ite_true, if_true,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.reduceAdd,Nat.reduceAdd] using @fullFactor_step_atom_contains (ha0_0_10 j) false 0 10 j (ha0_0_10_contains j)
lemma ha0_0_12_eq (j : Fin 7) : ha0_0_12 j = ((ha0_0_11 j).mul (piI.mul (rcast (atomPoints j).t))).scale 1 12 := by fin_cases j <;> decide +kernel
lemma ha0_0_12_contains (j : Fin 7) : (ha0_0_12 j).Contains (fullFactor false 0 12 ((j.val:ℝ)/6)) := by
  rw [ha0_0_12_eq]
  simpa only [Bool.false_eq_true,ite_false, if_false,ite_true, if_true,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.reduceAdd,Nat.reduceAdd] using @fullFactor_step_atom_contains (ha0_0_11 j) false 0 11 j (ha0_0_11_contains j)
lemma ha0_0_13_eq (j : Fin 7) : ha0_0_13 j = ((ha0_0_12 j).mul (piI.mul (rcast (atomPoints j).t))).scale 1 13 := by fin_cases j <;> decide +kernel
lemma ha0_0_13_contains (j : Fin 7) : (ha0_0_13 j).Contains (fullFactor false 0 13 ((j.val:ℝ)/6)) := by
  rw [ha0_0_13_eq]
  simpa only [Bool.false_eq_true,ite_false, if_false,ite_true, if_true,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.reduceAdd,Nat.reduceAdd] using @fullFactor_step_atom_contains (ha0_0_12 j) false 0 12 j (ha0_0_12_contains j)
lemma ha0_0_14_eq (j : Fin 7) : ha0_0_14 j = ((ha0_0_13 j).mul (piI.mul (rcast (atomPoints j).t))).scale 1 14 := by fin_cases j <;> decide +kernel
lemma ha0_0_14_contains (j : Fin 7) : (ha0_0_14 j).Contains (fullFactor false 0 14 ((j.val:ℝ)/6)) := by
  rw [ha0_0_14_eq]
  simpa only [Bool.false_eq_true,ite_false, if_false,ite_true, if_true,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.reduceAdd,Nat.reduceAdd] using @fullFactor_step_atom_contains (ha0_0_13 j) false 0 13 j (ha0_0_13_contains j)
lemma ha0_0_15_eq (j : Fin 7) : ha0_0_15 j = ((ha0_0_14 j).mul (piI.mul (rcast (atomPoints j).t))).scale 1 15 := by fin_cases j <;> decide +kernel
lemma ha0_0_15_contains (j : Fin 7) : (ha0_0_15 j).Contains (fullFactor false 0 15 ((j.val:ℝ)/6)) := by
  rw [ha0_0_15_eq]
  simpa only [Bool.false_eq_true,ite_false, if_false,ite_true, if_true,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.reduceAdd,Nat.reduceAdd] using @fullFactor_step_atom_contains (ha0_0_14 j) false 0 14 j (ha0_0_14_contains j)
lemma ha0_0_16_eq (j : Fin 7) : ha0_0_16 j = ((ha0_0_15 j).mul (piI.mul (rcast (atomPoints j).t))).scale 1 16 := by fin_cases j <;> decide +kernel
lemma ha0_0_16_contains (j : Fin 7) : (ha0_0_16 j).Contains (fullFactor false 0 16 ((j.val:ℝ)/6)) := by
  rw [ha0_0_16_eq]
  simpa only [Bool.false_eq_true,ite_false, if_false,ite_true, if_true,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.reduceAdd,Nat.reduceAdd] using @fullFactor_step_atom_contains (ha0_0_15 j) false 0 15 j (ha0_0_15_contains j)
lemma ha0_0_17_eq (j : Fin 7) : ha0_0_17 j = ((ha0_0_16 j).mul (piI.mul (rcast (atomPoints j).t))).scale 1 17 := by fin_cases j <;> decide +kernel
lemma ha0_0_17_contains (j : Fin 7) : (ha0_0_17 j).Contains (fullFactor false 0 17 ((j.val:ℝ)/6)) := by
  rw [ha0_0_17_eq]
  simpa only [Bool.false_eq_true,ite_false, if_false,ite_true, if_true,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.reduceAdd,Nat.reduceAdd] using @fullFactor_step_atom_contains (ha0_0_16 j) false 0 16 j (ha0_0_16_contains j)
lemma ha0_0_18_eq (j : Fin 7) : ha0_0_18 j = ((ha0_0_17 j).mul (piI.mul (rcast (atomPoints j).t))).scale 1 18 := by fin_cases j <;> decide +kernel
lemma ha0_0_18_contains (j : Fin 7) : (ha0_0_18 j).Contains (fullFactor false 0 18 ((j.val:ℝ)/6)) := by
  rw [ha0_0_18_eq]
  simpa only [Bool.false_eq_true,ite_false, if_false,ite_true, if_true,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.reduceAdd,Nat.reduceAdd] using @fullFactor_step_atom_contains (ha0_0_17 j) false 0 17 j (ha0_0_17_contains j)
lemma ha0_0_19_eq (j : Fin 7) : ha0_0_19 j = ((ha0_0_18 j).mul (piI.mul (rcast (atomPoints j).t))).scale 1 19 := by fin_cases j <;> decide +kernel
lemma ha0_0_19_contains (j : Fin 7) : (ha0_0_19 j).Contains (fullFactor false 0 19 ((j.val:ℝ)/6)) := by
  rw [ha0_0_19_eq]
  simpa only [Bool.false_eq_true,ite_false, if_false,ite_true, if_true,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.reduceAdd,Nat.reduceAdd] using @fullFactor_step_atom_contains (ha0_0_18 j) false 0 18 j (ha0_0_18_contains j)
lemma hk0_0_20_contains (j : Fin 6) (i k : Fin 16) :
    (hk0_0_20 j i k).Contains (fullFactor false 0 20 (quadraturePoint j.val (16*i.val+k.val))) := by
  simpa only [hk0_0_20,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using @momentPower_direct_full (power0 j i k) (mpower0_20 j i k) (quadraturePoint j.val (16*i.val+k.val)) 0 20 (power0_contains j i k) (mpower0_20_contains j i k)
lemma ha0_0_20_eq (j : Fin 7) : ha0_0_20 j = ((ha0_0_19 j).mul (piI.mul (rcast (atomPoints j).t))).scale 1 20 := by fin_cases j <;> decide +kernel
lemma ha0_0_20_contains (j : Fin 7) : (ha0_0_20 j).Contains (fullFactor false 0 20 ((j.val:ℝ)/6)) := by
  rw [ha0_0_20_eq]
  simpa only [Bool.false_eq_true,ite_false, if_false,ite_true, if_true,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.reduceAdd,Nat.reduceAdd] using @fullFactor_step_atom_contains (ha0_0_19 j) false 0 19 j (ha0_0_19_contains j)
lemma ha0_1_0_eq (j : Fin 7) : ha0_1_0 j = atomKernel0_0 j := by fin_cases j <;> decide +kernel
lemma ha0_1_0_contains (j : Fin 7) : (ha0_1_0 j).Contains (fullFactor true 0 0 ((j.val:ℝ)/6)) := by
  rw [ha0_1_0_eq]
  simpa only [fullFactor,ite_true, if_true] using atomKernel0_0_contains j
lemma ha0_1_1_eq (j : Fin 7) : ha0_1_1 j = ((ha0_1_0 j).mul (piI.mul (atomPoints j).z)).scale 1 1 := by fin_cases j <;> decide +kernel
lemma ha0_1_1_contains (j : Fin 7) : (ha0_1_1 j).Contains (fullFactor true 0 1 ((j.val:ℝ)/6)) := by
  rw [ha0_1_1_eq]
  simpa only [Bool.false_eq_true,ite_false, if_false,ite_true, if_true,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.reduceAdd,Nat.reduceAdd] using @fullFactor_step_atom_contains (ha0_1_0 j) true 0 0 j (ha0_1_0_contains j)
lemma ha0_1_2_eq (j : Fin 7) : ha0_1_2 j = ((ha0_1_1 j).mul (piI.mul (atomPoints j).z)).scale 1 2 := by fin_cases j <;> decide +kernel
lemma ha0_1_2_contains (j : Fin 7) : (ha0_1_2 j).Contains (fullFactor true 0 2 ((j.val:ℝ)/6)) := by
  rw [ha0_1_2_eq]
  simpa only [Bool.false_eq_true,ite_false, if_false,ite_true, if_true,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.reduceAdd,Nat.reduceAdd] using @fullFactor_step_atom_contains (ha0_1_1 j) true 0 1 j (ha0_1_1_contains j)
lemma ha0_1_3_eq (j : Fin 7) : ha0_1_3 j = ((ha0_1_2 j).mul (piI.mul (atomPoints j).z)).scale 1 3 := by fin_cases j <;> decide +kernel
lemma ha0_1_3_contains (j : Fin 7) : (ha0_1_3 j).Contains (fullFactor true 0 3 ((j.val:ℝ)/6)) := by
  rw [ha0_1_3_eq]
  simpa only [Bool.false_eq_true,ite_false, if_false,ite_true, if_true,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.reduceAdd,Nat.reduceAdd] using @fullFactor_step_atom_contains (ha0_1_2 j) true 0 2 j (ha0_1_2_contains j)
lemma ha0_1_4_eq (j : Fin 7) : ha0_1_4 j = ((ha0_1_3 j).mul (piI.mul (atomPoints j).z)).scale 1 4 := by fin_cases j <;> decide +kernel
lemma ha0_1_4_contains (j : Fin 7) : (ha0_1_4 j).Contains (fullFactor true 0 4 ((j.val:ℝ)/6)) := by
  rw [ha0_1_4_eq]
  simpa only [Bool.false_eq_true,ite_false, if_false,ite_true, if_true,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.reduceAdd,Nat.reduceAdd] using @fullFactor_step_atom_contains (ha0_1_3 j) true 0 3 j (ha0_1_3_contains j)
lemma ha0_1_5_eq (j : Fin 7) : ha0_1_5 j = ((ha0_1_4 j).mul (piI.mul (atomPoints j).z)).scale 1 5 := by fin_cases j <;> decide +kernel
lemma ha0_1_5_contains (j : Fin 7) : (ha0_1_5 j).Contains (fullFactor true 0 5 ((j.val:ℝ)/6)) := by
  rw [ha0_1_5_eq]
  simpa only [Bool.false_eq_true,ite_false, if_false,ite_true, if_true,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.reduceAdd,Nat.reduceAdd] using @fullFactor_step_atom_contains (ha0_1_4 j) true 0 4 j (ha0_1_4_contains j)
lemma ha0_1_6_eq (j : Fin 7) : ha0_1_6 j = ((ha0_1_5 j).mul (piI.mul (atomPoints j).z)).scale 1 6 := by fin_cases j <;> decide +kernel
lemma ha0_1_6_contains (j : Fin 7) : (ha0_1_6 j).Contains (fullFactor true 0 6 ((j.val:ℝ)/6)) := by
  rw [ha0_1_6_eq]
  simpa only [Bool.false_eq_true,ite_false, if_false,ite_true, if_true,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.reduceAdd,Nat.reduceAdd] using @fullFactor_step_atom_contains (ha0_1_5 j) true 0 5 j (ha0_1_5_contains j)
lemma ha0_1_7_eq (j : Fin 7) : ha0_1_7 j = ((ha0_1_6 j).mul (piI.mul (atomPoints j).z)).scale 1 7 := by fin_cases j <;> decide +kernel
lemma ha0_1_7_contains (j : Fin 7) : (ha0_1_7 j).Contains (fullFactor true 0 7 ((j.val:ℝ)/6)) := by
  rw [ha0_1_7_eq]
  simpa only [Bool.false_eq_true,ite_false, if_false,ite_true, if_true,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.reduceAdd,Nat.reduceAdd] using @fullFactor_step_atom_contains (ha0_1_6 j) true 0 6 j (ha0_1_6_contains j)
lemma ha0_1_8_eq (j : Fin 7) : ha0_1_8 j = ((ha0_1_7 j).mul (piI.mul (atomPoints j).z)).scale 1 8 := by fin_cases j <;> decide +kernel
lemma ha0_1_8_contains (j : Fin 7) : (ha0_1_8 j).Contains (fullFactor true 0 8 ((j.val:ℝ)/6)) := by
  rw [ha0_1_8_eq]
  simpa only [Bool.false_eq_true,ite_false, if_false,ite_true, if_true,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.reduceAdd,Nat.reduceAdd] using @fullFactor_step_atom_contains (ha0_1_7 j) true 0 7 j (ha0_1_7_contains j)
lemma ha0_1_9_eq (j : Fin 7) : ha0_1_9 j = ((ha0_1_8 j).mul (piI.mul (atomPoints j).z)).scale 1 9 := by fin_cases j <;> decide +kernel
lemma ha0_1_9_contains (j : Fin 7) : (ha0_1_9 j).Contains (fullFactor true 0 9 ((j.val:ℝ)/6)) := by
  rw [ha0_1_9_eq]
  simpa only [Bool.false_eq_true,ite_false, if_false,ite_true, if_true,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.reduceAdd,Nat.reduceAdd] using @fullFactor_step_atom_contains (ha0_1_8 j) true 0 8 j (ha0_1_8_contains j)
lemma ha0_1_10_eq (j : Fin 7) : ha0_1_10 j = ((ha0_1_9 j).mul (piI.mul (atomPoints j).z)).scale 1 10 := by fin_cases j <;> decide +kernel
lemma ha0_1_10_contains (j : Fin 7) : (ha0_1_10 j).Contains (fullFactor true 0 10 ((j.val:ℝ)/6)) := by
  rw [ha0_1_10_eq]
  simpa only [Bool.false_eq_true,ite_false, if_false,ite_true, if_true,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.reduceAdd,Nat.reduceAdd] using @fullFactor_step_atom_contains (ha0_1_9 j) true 0 9 j (ha0_1_9_contains j)
lemma ha0_1_11_eq (j : Fin 7) : ha0_1_11 j = ((ha0_1_10 j).mul (piI.mul (atomPoints j).z)).scale 1 11 := by fin_cases j <;> decide +kernel
lemma ha0_1_11_contains (j : Fin 7) : (ha0_1_11 j).Contains (fullFactor true 0 11 ((j.val:ℝ)/6)) := by
  rw [ha0_1_11_eq]
  simpa only [Bool.false_eq_true,ite_false, if_false,ite_true, if_true,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.reduceAdd,Nat.reduceAdd] using @fullFactor_step_atom_contains (ha0_1_10 j) true 0 10 j (ha0_1_10_contains j)
lemma ha0_1_12_eq (j : Fin 7) : ha0_1_12 j = ((ha0_1_11 j).mul (piI.mul (atomPoints j).z)).scale 1 12 := by fin_cases j <;> decide +kernel
lemma ha0_1_12_contains (j : Fin 7) : (ha0_1_12 j).Contains (fullFactor true 0 12 ((j.val:ℝ)/6)) := by
  rw [ha0_1_12_eq]
  simpa only [Bool.false_eq_true,ite_false, if_false,ite_true, if_true,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.reduceAdd,Nat.reduceAdd] using @fullFactor_step_atom_contains (ha0_1_11 j) true 0 11 j (ha0_1_11_contains j)
lemma ha0_1_13_eq (j : Fin 7) : ha0_1_13 j = ((ha0_1_12 j).mul (piI.mul (atomPoints j).z)).scale 1 13 := by fin_cases j <;> decide +kernel
lemma ha0_1_13_contains (j : Fin 7) : (ha0_1_13 j).Contains (fullFactor true 0 13 ((j.val:ℝ)/6)) := by
  rw [ha0_1_13_eq]
  simpa only [Bool.false_eq_true,ite_false, if_false,ite_true, if_true,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.reduceAdd,Nat.reduceAdd] using @fullFactor_step_atom_contains (ha0_1_12 j) true 0 12 j (ha0_1_12_contains j)
lemma ha0_1_14_eq (j : Fin 7) : ha0_1_14 j = ((ha0_1_13 j).mul (piI.mul (atomPoints j).z)).scale 1 14 := by fin_cases j <;> decide +kernel
lemma ha0_1_14_contains (j : Fin 7) : (ha0_1_14 j).Contains (fullFactor true 0 14 ((j.val:ℝ)/6)) := by
  rw [ha0_1_14_eq]
  simpa only [Bool.false_eq_true,ite_false, if_false,ite_true, if_true,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.reduceAdd,Nat.reduceAdd] using @fullFactor_step_atom_contains (ha0_1_13 j) true 0 13 j (ha0_1_13_contains j)
lemma ha0_1_15_eq (j : Fin 7) : ha0_1_15 j = ((ha0_1_14 j).mul (piI.mul (atomPoints j).z)).scale 1 15 := by fin_cases j <;> decide +kernel
lemma ha0_1_15_contains (j : Fin 7) : (ha0_1_15 j).Contains (fullFactor true 0 15 ((j.val:ℝ)/6)) := by
  rw [ha0_1_15_eq]
  simpa only [Bool.false_eq_true,ite_false, if_false,ite_true, if_true,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.reduceAdd,Nat.reduceAdd] using @fullFactor_step_atom_contains (ha0_1_14 j) true 0 14 j (ha0_1_14_contains j)
lemma ha0_1_16_eq (j : Fin 7) : ha0_1_16 j = ((ha0_1_15 j).mul (piI.mul (atomPoints j).z)).scale 1 16 := by fin_cases j <;> decide +kernel
lemma ha0_1_16_contains (j : Fin 7) : (ha0_1_16 j).Contains (fullFactor true 0 16 ((j.val:ℝ)/6)) := by
  rw [ha0_1_16_eq]
  simpa only [Bool.false_eq_true,ite_false, if_false,ite_true, if_true,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.reduceAdd,Nat.reduceAdd] using @fullFactor_step_atom_contains (ha0_1_15 j) true 0 15 j (ha0_1_15_contains j)
lemma ha0_1_17_eq (j : Fin 7) : ha0_1_17 j = ((ha0_1_16 j).mul (piI.mul (atomPoints j).z)).scale 1 17 := by fin_cases j <;> decide +kernel
lemma ha0_1_17_contains (j : Fin 7) : (ha0_1_17 j).Contains (fullFactor true 0 17 ((j.val:ℝ)/6)) := by
  rw [ha0_1_17_eq]
  simpa only [Bool.false_eq_true,ite_false, if_false,ite_true, if_true,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.reduceAdd,Nat.reduceAdd] using @fullFactor_step_atom_contains (ha0_1_16 j) true 0 16 j (ha0_1_16_contains j)
lemma ha0_1_18_eq (j : Fin 7) : ha0_1_18 j = ((ha0_1_17 j).mul (piI.mul (atomPoints j).z)).scale 1 18 := by fin_cases j <;> decide +kernel
lemma ha0_1_18_contains (j : Fin 7) : (ha0_1_18 j).Contains (fullFactor true 0 18 ((j.val:ℝ)/6)) := by
  rw [ha0_1_18_eq]
  simpa only [Bool.false_eq_true,ite_false, if_false,ite_true, if_true,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.reduceAdd,Nat.reduceAdd] using @fullFactor_step_atom_contains (ha0_1_17 j) true 0 17 j (ha0_1_17_contains j)
lemma ha0_1_19_eq (j : Fin 7) : ha0_1_19 j = ((ha0_1_18 j).mul (piI.mul (atomPoints j).z)).scale 1 19 := by fin_cases j <;> decide +kernel
lemma ha0_1_19_contains (j : Fin 7) : (ha0_1_19 j).Contains (fullFactor true 0 19 ((j.val:ℝ)/6)) := by
  rw [ha0_1_19_eq]
  simpa only [Bool.false_eq_true,ite_false, if_false,ite_true, if_true,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.reduceAdd,Nat.reduceAdd] using @fullFactor_step_atom_contains (ha0_1_18 j) true 0 18 j (ha0_1_18_contains j)
lemma hk0_1_20_contains (j : Fin 6) (i k : Fin 16) :
    (hk0_1_20 j i k).Contains (fullFactor true 0 20 (quadraturePoint j.val (16*i.val+k.val))) := by
  simpa only [hk0_1_20,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using @momentPower_trans_full (kernel0_0 j i k) (mpower1_20 j i k) (quadraturePoint j.val (16*i.val+k.val)) 0 20 (kernel0_0_contains j i k) (mpower1_20_contains_g j i k)
lemma ha0_1_20_eq (j : Fin 7) : ha0_1_20 j = ((ha0_1_19 j).mul (piI.mul (atomPoints j).z)).scale 1 20 := by fin_cases j <;> decide +kernel
lemma ha0_1_20_contains (j : Fin 7) : (ha0_1_20 j).Contains (fullFactor true 0 20 ((j.val:ℝ)/6)) := by
  rw [ha0_1_20_eq]
  simpa only [Bool.false_eq_true,ite_false, if_false,ite_true, if_true,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.reduceAdd,Nat.reduceAdd] using @fullFactor_step_atom_contains (ha0_1_19 j) true 0 19 j (ha0_1_19_contains j)
end SharpPlanar.CachedData

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_HighMoments0_2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite interval certificates for the planar Fourier construction

These rational enclosures certify the numerical bounds in the sharp planar
Fourier construction of OpenAI. All interval endpoints are exact integers.
-/

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid Numerical
namespace hm0_1_0_20
lemma c0_0 : chunk 0 0 = s0_0 := by decide +kernel
lemma c0_1 : chunk 0 1 = s0_1 := by decide +kernel
lemma c0_2 : chunk 0 2 = s0_2 := by decide +kernel
lemma c0_3 : chunk 0 3 = s0_3 := by decide +kernel
lemma c0_4 : chunk 0 4 = s0_4 := by decide +kernel
lemma c0_5 : chunk 0 5 = s0_5 := by decide +kernel
lemma c0_6 : chunk 0 6 = s0_6 := by decide +kernel
lemma c0_7 : chunk 0 7 = s0_7 := by decide +kernel
lemma c0_8 : chunk 0 8 = s0_8 := by decide +kernel
lemma c0_9 : chunk 0 9 = s0_9 := by decide +kernel
lemma c0_10 : chunk 0 10 = s0_10 := by decide +kernel
lemma c0_11 : chunk 0 11 = s0_11 := by decide +kernel
lemma c0_12 : chunk 0 12 = s0_12 := by decide +kernel
lemma c0_13 : chunk 0 13 = s0_13 := by decide +kernel
lemma c0_14 : chunk 0 14 = s0_14 := by decide +kernel
lemma c0_15 : chunk 0 15 = s0_15 := by decide +kernel
lemma s0_eq (i : Fin 16) : chunk 0 i = s0 i := by
  fin_cases i
  · exact c0_0
  · exact c0_1
  · exact c0_2
  · exact c0_3
  · exact c0_4
  · exact c0_5
  · exact c0_6
  · exact c0_7
  · exact c0_8
  · exact c0_9
  · exact c0_10
  · exact c0_11
  · exact c0_12
  · exact c0_13
  · exact c0_14
  · exact c0_15
lemma c1_0 : chunk 1 0 = s1_0 := by decide +kernel
lemma c1_1 : chunk 1 1 = s1_1 := by decide +kernel
lemma c1_2 : chunk 1 2 = s1_2 := by decide +kernel
lemma c1_3 : chunk 1 3 = s1_3 := by decide +kernel
lemma c1_4 : chunk 1 4 = s1_4 := by decide +kernel
lemma c1_5 : chunk 1 5 = s1_5 := by decide +kernel
lemma c1_6 : chunk 1 6 = s1_6 := by decide +kernel
lemma c1_7 : chunk 1 7 = s1_7 := by decide +kernel
lemma c1_8 : chunk 1 8 = s1_8 := by decide +kernel
lemma c1_9 : chunk 1 9 = s1_9 := by decide +kernel
lemma c1_10 : chunk 1 10 = s1_10 := by decide +kernel
lemma c1_11 : chunk 1 11 = s1_11 := by decide +kernel
lemma c1_12 : chunk 1 12 = s1_12 := by decide +kernel
lemma c1_13 : chunk 1 13 = s1_13 := by decide +kernel
lemma c1_14 : chunk 1 14 = s1_14 := by decide +kernel
lemma c1_15 : chunk 1 15 = s1_15 := by decide +kernel
lemma s1_eq (i : Fin 16) : chunk 1 i = s1 i := by
  fin_cases i
  · exact c1_0
  · exact c1_1
  · exact c1_2
  · exact c1_3
  · exact c1_4
  · exact c1_5
  · exact c1_6
  · exact c1_7
  · exact c1_8
  · exact c1_9
  · exact c1_10
  · exact c1_11
  · exact c1_12
  · exact c1_13
  · exact c1_14
  · exact c1_15
lemma c2_0 : chunk 2 0 = s2_0 := by decide +kernel
lemma c2_1 : chunk 2 1 = s2_1 := by decide +kernel
lemma c2_2 : chunk 2 2 = s2_2 := by decide +kernel
lemma c2_3 : chunk 2 3 = s2_3 := by decide +kernel
lemma c2_4 : chunk 2 4 = s2_4 := by decide +kernel
lemma c2_5 : chunk 2 5 = s2_5 := by decide +kernel
lemma c2_6 : chunk 2 6 = s2_6 := by decide +kernel
lemma c2_7 : chunk 2 7 = s2_7 := by decide +kernel
lemma c2_8 : chunk 2 8 = s2_8 := by decide +kernel
lemma c2_9 : chunk 2 9 = s2_9 := by decide +kernel
lemma c2_10 : chunk 2 10 = s2_10 := by decide +kernel
lemma c2_11 : chunk 2 11 = s2_11 := by decide +kernel
lemma c2_12 : chunk 2 12 = s2_12 := by decide +kernel
lemma c2_13 : chunk 2 13 = s2_13 := by decide +kernel
lemma c2_14 : chunk 2 14 = s2_14 := by decide +kernel
lemma c2_15 : chunk 2 15 = s2_15 := by decide +kernel
lemma s2_eq (i : Fin 16) : chunk 2 i = s2 i := by
  fin_cases i
  · exact c2_0
  · exact c2_1
  · exact c2_2
  · exact c2_3
  · exact c2_4
  · exact c2_5
  · exact c2_6
  · exact c2_7
  · exact c2_8
  · exact c2_9
  · exact c2_10
  · exact c2_11
  · exact c2_12
  · exact c2_13
  · exact c2_14
  · exact c2_15
lemma c3_0 : chunk 3 0 = s3_0 := by decide +kernel
lemma c3_1 : chunk 3 1 = s3_1 := by decide +kernel
lemma c3_2 : chunk 3 2 = s3_2 := by decide +kernel
lemma c3_3 : chunk 3 3 = s3_3 := by decide +kernel
lemma c3_4 : chunk 3 4 = s3_4 := by decide +kernel
lemma c3_5 : chunk 3 5 = s3_5 := by decide +kernel
lemma c3_6 : chunk 3 6 = s3_6 := by decide +kernel
lemma c3_7 : chunk 3 7 = s3_7 := by decide +kernel
lemma c3_8 : chunk 3 8 = s3_8 := by decide +kernel
lemma c3_9 : chunk 3 9 = s3_9 := by decide +kernel
lemma c3_10 : chunk 3 10 = s3_10 := by decide +kernel
lemma c3_11 : chunk 3 11 = s3_11 := by decide +kernel
lemma c3_12 : chunk 3 12 = s3_12 := by decide +kernel
lemma c3_13 : chunk 3 13 = s3_13 := by decide +kernel
lemma c3_14 : chunk 3 14 = s3_14 := by decide +kernel
lemma c3_15 : chunk 3 15 = s3_15 := by decide +kernel
lemma s3_eq (i : Fin 16) : chunk 3 i = s3 i := by
  fin_cases i
  · exact c3_0
  · exact c3_1
  · exact c3_2
  · exact c3_3
  · exact c3_4
  · exact c3_5
  · exact c3_6
  · exact c3_7
  · exact c3_8
  · exact c3_9
  · exact c3_10
  · exact c3_11
  · exact c3_12
  · exact c3_13
  · exact c3_14
  · exact c3_15
lemma c4_0 : chunk 4 0 = s4_0 := by decide +kernel
lemma c4_1 : chunk 4 1 = s4_1 := by decide +kernel
lemma c4_2 : chunk 4 2 = s4_2 := by decide +kernel
lemma c4_3 : chunk 4 3 = s4_3 := by decide +kernel
lemma c4_4 : chunk 4 4 = s4_4 := by decide +kernel
lemma c4_5 : chunk 4 5 = s4_5 := by decide +kernel
lemma c4_6 : chunk 4 6 = s4_6 := by decide +kernel
lemma c4_7 : chunk 4 7 = s4_7 := by decide +kernel
lemma c4_8 : chunk 4 8 = s4_8 := by decide +kernel
lemma c4_9 : chunk 4 9 = s4_9 := by decide +kernel
lemma c4_10 : chunk 4 10 = s4_10 := by decide +kernel
lemma c4_11 : chunk 4 11 = s4_11 := by decide +kernel
lemma c4_12 : chunk 4 12 = s4_12 := by decide +kernel
lemma c4_13 : chunk 4 13 = s4_13 := by decide +kernel
lemma c4_14 : chunk 4 14 = s4_14 := by decide +kernel
lemma c4_15 : chunk 4 15 = s4_15 := by decide +kernel
lemma s4_eq (i : Fin 16) : chunk 4 i = s4 i := by
  fin_cases i
  · exact c4_0
  · exact c4_1
  · exact c4_2
  · exact c4_3
  · exact c4_4
  · exact c4_5
  · exact c4_6
  · exact c4_7
  · exact c4_8
  · exact c4_9
  · exact c4_10
  · exact c4_11
  · exact c4_12
  · exact c4_13
  · exact c4_14
  · exact c4_15
lemma c5_0 : chunk 5 0 = s5_0 := by decide +kernel
lemma c5_1 : chunk 5 1 = s5_1 := by decide +kernel
lemma c5_2 : chunk 5 2 = s5_2 := by decide +kernel
lemma c5_3 : chunk 5 3 = s5_3 := by decide +kernel
lemma c5_4 : chunk 5 4 = s5_4 := by decide +kernel
lemma c5_5 : chunk 5 5 = s5_5 := by decide +kernel
lemma c5_6 : chunk 5 6 = s5_6 := by decide +kernel
lemma c5_7 : chunk 5 7 = s5_7 := by decide +kernel
lemma c5_8 : chunk 5 8 = s5_8 := by decide +kernel
lemma c5_9 : chunk 5 9 = s5_9 := by decide +kernel
lemma c5_10 : chunk 5 10 = s5_10 := by decide +kernel
lemma c5_11 : chunk 5 11 = s5_11 := by decide +kernel
lemma c5_12 : chunk 5 12 = s5_12 := by decide +kernel
lemma c5_13 : chunk 5 13 = s5_13 := by decide +kernel
lemma c5_14 : chunk 5 14 = s5_14 := by decide +kernel
lemma c5_15 : chunk 5 15 = s5_15 := by decide +kernel
lemma s5_eq (i : Fin 16) : chunk 5 i = s5 i := by
  fin_cases i
  · exact c5_0
  · exact c5_1
  · exact c5_2
  · exact c5_3
  · exact c5_4
  · exact c5_5
  · exact c5_6
  · exact c5_7
  · exact c5_8
  · exact c5_9
  · exact c5_10
  · exact c5_11
  · exact c5_12
  · exact c5_13
  · exact c5_14
  · exact c5_15
lemma sums_eq (j : Fin 6) (i : Fin 16) : chunk j i = sums j i := by
  fin_cases j
  · exact s0_eq i
  · exact s1_eq i
  · exact s2_eq i
  · exact s3_eq i
  · exact s4_eq i
  · exact s5_eq i
lemma checked : cachedMomentRuleBox density1 hk0_0_20 = ans := by
  change (finSum (fun j => (finSum (fun i => chunk j i)).scale 1 6)) = ans
  simp_rw [sums_eq]
  decide +kernel
lemma contains : ans.Contains (fullMomentRule true false 0 20) := by
  rw [← checked]
  exact @cached_density_rule_contains_g density1 hk0_0_20 (tableDensity true) (fullFactor false 0 20) density1_contains_g hk0_0_20_contains
lemma atomChecked : tableAtomBox true ha0_0_20 = atomAnswer := by decide +kernel
lemma atomContains : atomAnswer.Contains (fullMomentAtom true false 0 20) := by
  rw [← atomChecked]
  exact @fullAtomBox_contains true false ha0_0_20 0 20 ha0_0_20_contains
lemma realChecked : inflate (atomAnswer.add ans).re = realAnswer := by decide +kernel
lemma realContains : realAnswer.Contains (fullMoment true false 0 20) := by
  rw [← realChecked]
  exact fullMoment_contains atomContains contains (by norm_num) (by norm_num)
end hm0_1_0_20
end SharpPlanar.CachedData

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_HighMoments0_6
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite interval certificates for the planar Fourier construction

These rational enclosures certify the numerical bounds in the sharp planar
Fourier construction of OpenAI. All interval endpoints are exact integers.
-/

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid Numerical
namespace hm0_0_1_20
lemma c0_0 : chunk 0 0 = s0_0 := by decide +kernel
lemma c0_1 : chunk 0 1 = s0_1 := by decide +kernel
lemma c0_2 : chunk 0 2 = s0_2 := by decide +kernel
lemma c0_3 : chunk 0 3 = s0_3 := by decide +kernel
lemma c0_4 : chunk 0 4 = s0_4 := by decide +kernel
lemma c0_5 : chunk 0 5 = s0_5 := by decide +kernel
lemma c0_6 : chunk 0 6 = s0_6 := by decide +kernel
lemma c0_7 : chunk 0 7 = s0_7 := by decide +kernel
lemma c0_8 : chunk 0 8 = s0_8 := by decide +kernel
lemma c0_9 : chunk 0 9 = s0_9 := by decide +kernel
lemma c0_10 : chunk 0 10 = s0_10 := by decide +kernel
lemma c0_11 : chunk 0 11 = s0_11 := by decide +kernel
lemma c0_12 : chunk 0 12 = s0_12 := by decide +kernel
lemma c0_13 : chunk 0 13 = s0_13 := by decide +kernel
lemma c0_14 : chunk 0 14 = s0_14 := by decide +kernel
lemma c0_15 : chunk 0 15 = s0_15 := by decide +kernel
lemma s0_eq (i : Fin 16) : chunk 0 i = s0 i := by
  fin_cases i
  · exact c0_0
  · exact c0_1
  · exact c0_2
  · exact c0_3
  · exact c0_4
  · exact c0_5
  · exact c0_6
  · exact c0_7
  · exact c0_8
  · exact c0_9
  · exact c0_10
  · exact c0_11
  · exact c0_12
  · exact c0_13
  · exact c0_14
  · exact c0_15
lemma c1_0 : chunk 1 0 = s1_0 := by decide +kernel
lemma c1_1 : chunk 1 1 = s1_1 := by decide +kernel
lemma c1_2 : chunk 1 2 = s1_2 := by decide +kernel
lemma c1_3 : chunk 1 3 = s1_3 := by decide +kernel
lemma c1_4 : chunk 1 4 = s1_4 := by decide +kernel
lemma c1_5 : chunk 1 5 = s1_5 := by decide +kernel
lemma c1_6 : chunk 1 6 = s1_6 := by decide +kernel
lemma c1_7 : chunk 1 7 = s1_7 := by decide +kernel
lemma c1_8 : chunk 1 8 = s1_8 := by decide +kernel
lemma c1_9 : chunk 1 9 = s1_9 := by decide +kernel
lemma c1_10 : chunk 1 10 = s1_10 := by decide +kernel
lemma c1_11 : chunk 1 11 = s1_11 := by decide +kernel
lemma c1_12 : chunk 1 12 = s1_12 := by decide +kernel
lemma c1_13 : chunk 1 13 = s1_13 := by decide +kernel
lemma c1_14 : chunk 1 14 = s1_14 := by decide +kernel
lemma c1_15 : chunk 1 15 = s1_15 := by decide +kernel
lemma s1_eq (i : Fin 16) : chunk 1 i = s1 i := by
  fin_cases i
  · exact c1_0
  · exact c1_1
  · exact c1_2
  · exact c1_3
  · exact c1_4
  · exact c1_5
  · exact c1_6
  · exact c1_7
  · exact c1_8
  · exact c1_9
  · exact c1_10
  · exact c1_11
  · exact c1_12
  · exact c1_13
  · exact c1_14
  · exact c1_15
lemma c2_0 : chunk 2 0 = s2_0 := by decide +kernel
lemma c2_1 : chunk 2 1 = s2_1 := by decide +kernel
lemma c2_2 : chunk 2 2 = s2_2 := by decide +kernel
lemma c2_3 : chunk 2 3 = s2_3 := by decide +kernel
lemma c2_4 : chunk 2 4 = s2_4 := by decide +kernel
lemma c2_5 : chunk 2 5 = s2_5 := by decide +kernel
lemma c2_6 : chunk 2 6 = s2_6 := by decide +kernel
lemma c2_7 : chunk 2 7 = s2_7 := by decide +kernel
lemma c2_8 : chunk 2 8 = s2_8 := by decide +kernel
lemma c2_9 : chunk 2 9 = s2_9 := by decide +kernel
lemma c2_10 : chunk 2 10 = s2_10 := by decide +kernel
lemma c2_11 : chunk 2 11 = s2_11 := by decide +kernel
lemma c2_12 : chunk 2 12 = s2_12 := by decide +kernel
lemma c2_13 : chunk 2 13 = s2_13 := by decide +kernel
lemma c2_14 : chunk 2 14 = s2_14 := by decide +kernel
lemma c2_15 : chunk 2 15 = s2_15 := by decide +kernel
lemma s2_eq (i : Fin 16) : chunk 2 i = s2 i := by
  fin_cases i
  · exact c2_0
  · exact c2_1
  · exact c2_2
  · exact c2_3
  · exact c2_4
  · exact c2_5
  · exact c2_6
  · exact c2_7
  · exact c2_8
  · exact c2_9
  · exact c2_10
  · exact c2_11
  · exact c2_12
  · exact c2_13
  · exact c2_14
  · exact c2_15
lemma c3_0 : chunk 3 0 = s3_0 := by decide +kernel
lemma c3_1 : chunk 3 1 = s3_1 := by decide +kernel
lemma c3_2 : chunk 3 2 = s3_2 := by decide +kernel
lemma c3_3 : chunk 3 3 = s3_3 := by decide +kernel
lemma c3_4 : chunk 3 4 = s3_4 := by decide +kernel
lemma c3_5 : chunk 3 5 = s3_5 := by decide +kernel
lemma c3_6 : chunk 3 6 = s3_6 := by decide +kernel
lemma c3_7 : chunk 3 7 = s3_7 := by decide +kernel
lemma c3_8 : chunk 3 8 = s3_8 := by decide +kernel
lemma c3_9 : chunk 3 9 = s3_9 := by decide +kernel
lemma c3_10 : chunk 3 10 = s3_10 := by decide +kernel
lemma c3_11 : chunk 3 11 = s3_11 := by decide +kernel
lemma c3_12 : chunk 3 12 = s3_12 := by decide +kernel
lemma c3_13 : chunk 3 13 = s3_13 := by decide +kernel
lemma c3_14 : chunk 3 14 = s3_14 := by decide +kernel
lemma c3_15 : chunk 3 15 = s3_15 := by decide +kernel
lemma s3_eq (i : Fin 16) : chunk 3 i = s3 i := by
  fin_cases i
  · exact c3_0
  · exact c3_1
  · exact c3_2
  · exact c3_3
  · exact c3_4
  · exact c3_5
  · exact c3_6
  · exact c3_7
  · exact c3_8
  · exact c3_9
  · exact c3_10
  · exact c3_11
  · exact c3_12
  · exact c3_13
  · exact c3_14
  · exact c3_15
lemma c4_0 : chunk 4 0 = s4_0 := by decide +kernel
lemma c4_1 : chunk 4 1 = s4_1 := by decide +kernel
lemma c4_2 : chunk 4 2 = s4_2 := by decide +kernel
lemma c4_3 : chunk 4 3 = s4_3 := by decide +kernel
lemma c4_4 : chunk 4 4 = s4_4 := by decide +kernel
lemma c4_5 : chunk 4 5 = s4_5 := by decide +kernel
lemma c4_6 : chunk 4 6 = s4_6 := by decide +kernel
lemma c4_7 : chunk 4 7 = s4_7 := by decide +kernel
lemma c4_8 : chunk 4 8 = s4_8 := by decide +kernel
lemma c4_9 : chunk 4 9 = s4_9 := by decide +kernel
lemma c4_10 : chunk 4 10 = s4_10 := by decide +kernel
lemma c4_11 : chunk 4 11 = s4_11 := by decide +kernel
lemma c4_12 : chunk 4 12 = s4_12 := by decide +kernel
lemma c4_13 : chunk 4 13 = s4_13 := by decide +kernel
lemma c4_14 : chunk 4 14 = s4_14 := by decide +kernel
lemma c4_15 : chunk 4 15 = s4_15 := by decide +kernel
lemma s4_eq (i : Fin 16) : chunk 4 i = s4 i := by
  fin_cases i
  · exact c4_0
  · exact c4_1
  · exact c4_2
  · exact c4_3
  · exact c4_4
  · exact c4_5
  · exact c4_6
  · exact c4_7
  · exact c4_8
  · exact c4_9
  · exact c4_10
  · exact c4_11
  · exact c4_12
  · exact c4_13
  · exact c4_14
  · exact c4_15
lemma c5_0 : chunk 5 0 = s5_0 := by decide +kernel
lemma c5_1 : chunk 5 1 = s5_1 := by decide +kernel
lemma c5_2 : chunk 5 2 = s5_2 := by decide +kernel
lemma c5_3 : chunk 5 3 = s5_3 := by decide +kernel
lemma c5_4 : chunk 5 4 = s5_4 := by decide +kernel
lemma c5_5 : chunk 5 5 = s5_5 := by decide +kernel
lemma c5_6 : chunk 5 6 = s5_6 := by decide +kernel
lemma c5_7 : chunk 5 7 = s5_7 := by decide +kernel
lemma c5_8 : chunk 5 8 = s5_8 := by decide +kernel
lemma c5_9 : chunk 5 9 = s5_9 := by decide +kernel
lemma c5_10 : chunk 5 10 = s5_10 := by decide +kernel
lemma c5_11 : chunk 5 11 = s5_11 := by decide +kernel
lemma c5_12 : chunk 5 12 = s5_12 := by decide +kernel
lemma c5_13 : chunk 5 13 = s5_13 := by decide +kernel
lemma c5_14 : chunk 5 14 = s5_14 := by decide +kernel
lemma c5_15 : chunk 5 15 = s5_15 := by decide +kernel
lemma s5_eq (i : Fin 16) : chunk 5 i = s5 i := by
  fin_cases i
  · exact c5_0
  · exact c5_1
  · exact c5_2
  · exact c5_3
  · exact c5_4
  · exact c5_5
  · exact c5_6
  · exact c5_7
  · exact c5_8
  · exact c5_9
  · exact c5_10
  · exact c5_11
  · exact c5_12
  · exact c5_13
  · exact c5_14
  · exact c5_15
lemma sums_eq (j : Fin 6) (i : Fin 16) : chunk j i = sums j i := by
  fin_cases j
  · exact s0_eq i
  · exact s1_eq i
  · exact s2_eq i
  · exact s3_eq i
  · exact s4_eq i
  · exact s5_eq i
lemma checked : cachedMomentRuleBox density0 hk0_1_20 = ans := by
  change (finSum (fun j => (finSum (fun i => chunk j i)).scale 1 6)) = ans
  simp_rw [sums_eq]
  decide +kernel
lemma contains : ans.Contains (fullMomentRule false true 0 20) := by
  rw [← checked]
  exact @cached_density_rule_contains_g density0 hk0_1_20 (tableDensity false) (fullFactor true 0 20) density0_contains_g hk0_1_20_contains
lemma atomChecked : tableAtomBox false ha0_1_20 = atomAnswer := by decide +kernel
lemma atomContains : atomAnswer.Contains (fullMomentAtom false true 0 20) := by
  rw [← atomChecked]
  exact @fullAtomBox_contains false true ha0_1_20 0 20 ha0_1_20_contains
lemma realChecked : inflate (atomAnswer.add ans).re = realAnswer := by decide +kernel
lemma realContains : realAnswer.Contains (fullMoment false true 0 20) := by
  rw [← realChecked]
  exact fullMoment_contains atomContains contains (by norm_num) (by norm_num)
end hm0_0_1_20
end SharpPlanar.CachedData

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Bernstein0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite interval certificates for the planar Fourier construction

These rational enclosures certify the numerical bounds in the sharp planar
Fourier construction of OpenAI. All interval endpoints are exact integers.
-/

namespace SharpPlanar.Bernstein0
open IntegerIntervals IntegerBasis Numerical CachedData
namespace N1_right
lemma t20_checked : ((hm0_1_0_20.realAnswer).add hm0_0_1_20.realAnswer).scale (1) 1048576=t20 := by decide +kernel
lemma t20_contains_g_oai : t20.Contains (sourcePower true 0 (1/2) 0 20) := by
  rw [← t20_checked]
  convert RBox.contains_scale_g (RBox.contains_add_g hm0_1_0_20.realContains hm0_0_1_20.realContains) (1) 1048576 (by norm_num) using 1
  all_goals try with_reducible_and_instances rfl
  norm_num [sourcePower,normalizedH]
end N1_right
end SharpPlanar.Bernstein0

end OAI
end

theorem solution : type_of% @OAI.SharpPlanar.Bernstein0.N1_right.t20_contains_g_oai := @OAI.SharpPlanar.Bernstein0.N1_right.t20_contains_g_oai
