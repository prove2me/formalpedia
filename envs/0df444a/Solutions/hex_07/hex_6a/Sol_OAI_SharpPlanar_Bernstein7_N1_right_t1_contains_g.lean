-- Prove2me | solution 1 for OAI.SharpPlanar.Bernstein7.N1_right.t1_contains_g
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-09T02:41:02.055172+00:00
-- url     : https://prove2.me/submissions/29d4b2aa-2545-45c7-b8a4-27d95d3f6742

import Mathlib
import Definitions.hex_4d.hex_d0.Def_OAIQ098G079
import Definitions.hex_15.hex_ea.Def_OAIQ098G083
import Definitions.hex_14.hex_b2.Def_OAIQ098G344
import Definitions.hex_47.hex_81.Def_OAIQ098G382
import Definitions.hex_1d.hex_6e.Def_OAIQ098G1319
import Definitions.hex_ac.hex_96.Def_OAIQ098G1333
import Definitions.hex_29.hex_3e.Def_OAIQ098G1342
import Definitions.hex_b8.hex_9f.Def_OAIQ098G1464
import Definitions.hex_ef.hex_af.Def_OAIQ098G1682
import Theorems.hex_68.hex_88.Thm_OAI_SharpPlanar_CachedData_density1_contains_g
import Theorems.hex_c4.hex_90.Thm_OAI_SharpPlanar_CachedData_hm7_0_1_3_realContains_g
import Theorems.hex_19.hex_de.Thm_OAI_SharpPlanar_CachedData_hm7_1_0_3_atomContains_g
import Theorems.hex_9b.hex_56.Thm_OAI_SharpPlanar_CachedData_hm7_1_0_3_sums_eq_g
import Theorems.hex_50.hex_29.Thm_OAI_SharpPlanar_CachedData_mpower0_2_contains_g
import Theorems.hex_95.hex_40.Thm_OAI_SharpPlanar_CachedData_mpower0_3_eq_g
import Theorems.hex_53.hex_bb.Thm_OAI_SharpPlanar_CachedData_power6_contains_g
import Theorems.hex_ad.hex_8d.Thm_OAI_SharpPlanar_CachedData_power7_eq_g
import Theorems.hex_95.hex_d8.Thm_OAI_SharpPlanar_IntegerBasis_exp_direct_step_g
import Theorems.hex_42.hex_df.Thm_OAI_SharpPlanar_IntegerGrid_gridRows_contains_g
import Theorems.hex_d8.hex_b9.Thm_OAI_SharpPlanar_IntegerIntervals_CBox_contains_add_g
import Theorems.hex_c1.hex_84.Thm_OAI_SharpPlanar_IntegerIntervals_CBox_contains_mul_g
import Theorems.hex_3c.hex_f8.Thm_OAI_SharpPlanar_IntegerIntervals_CBox_contains_scale_g
import Theorems.hex_fe.hex_a4.Thm_OAI_SharpPlanar_IntegerIntervals_RBox_contains_add_g
import Theorems.hex_ce.hex_45.Thm_OAI_SharpPlanar_IntegerIntervals_RBox_contains_scale_g
import Theorems.hex_75.hex_a7.Thm_OAI_SharpPlanar_IntegerIntervals_RBox_neg_contains_g
import Theorems.hex_65.hex_5e.Thm_OAI_SharpPlanar_IntegerIntervals_piI_contains_g
import Theorems.hex_8a.hex_74.Thm_OAI_SharpPlanar_IntegerIntervals_rcast_contains_g
import Theorems.hex_ac.hex_f6.Thm_OAI_SharpPlanar_Numerical_inflate_contains_g
import Theorems.hex_1d.hex_90.Thm_OAI_SharpPlanar_cached_density_rule_contains_g
import Theorems.hex_ac.hex_a3.Thm_OAI_SharpPlanar_directMoment_rule_error_g
import Theorems.hex_15.hex_8d.Thm_OAI_SharpPlanar_table_range_mass_g
import Theorems.hex_0d.hex_d9.Thm_OAI_SharpPlanar_transformedMoment_rule_error_g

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
lemma factor_step_contains {a b : CBox} {w z : ℂ} (ha : a.Contains w)
    (hb : b.Contains z) (ell : ℕ) :
    ((a.mul b).scale 1 (ell+1)).Contains (w*z/((ell+1:ℕ):ℂ)) := by
  have hh := CBox.contains_scale_g (CBox.contains_mul_g ha hb) 1 (ell+1) (by omega)
  convert hh using 1 <;> first | (with_reducible_and_instances rfl) | (push_cast <;> ring)
end SharpPlanar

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
lemma fullMoment_contains {a tr : Bool} {m : ℝ} {ell : ℕ} {ab rb : CBox}
    (ha : ab.Contains (fullMomentAtom a tr m ell))
    (hr : rb.Contains (fullMomentRule a tr m ell)) (hm0 : 0 ≤ m) (hm1 : m ≤ 100) :
    (inflate (ab.add rb).re).Contains (fullMoment a tr m ell) := by
  apply inflate_contains_g (CBox.contains_add_g ha hr).1
  unfold fullMoment
  have he := (Complex.abs_re_le_norm (fullMomentIntegral a tr m ell-fullMomentRule a tr m ell)).trans_lt
    (fullMoment_error a tr hm0 hm1 ell)
  simpa only [Complex.add_re,Complex.sub_re,add_sub_add_left_eq_sub] using he
end SharpPlanar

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
end SharpPlanar

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_MomentPowers5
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
lemma mpower0_3_contains (j : Fin 6) (i k : Fin 16) :
    (mpower0_3 j i k).Contains (momentPower 3 ((quadraturePoint j.val (16*i.val+k.val)))) := by
  rw [← mpower0_3_eq_g]
  exact momentPower_step_contains (mpower0_2_contains_g j i k) (momentPower_direct_step_contains j i k)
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
lemma power7_contains (j : Fin 6) (i k : Fin 16) :
    (power7 j i k).Contains (Complex.exp (-Complex.I*Real.pi*quadraturePoint j.val (16*i.val+k.val)*(7:ℕ))) := by
  rw [← power7_eq_g]
  unfold power7Expr
  convert exp_direct_step_g (power6_contains_g j i k) (gridRows_contains_g j i k).2.2.2.1 using 1
  all_goals try with_reducible_and_instances rfl
  norm_num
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
end SharpPlanar

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_HighHeaders7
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
lemma hk7_0_3_contains (j : Fin 6) (i k : Fin 16) :
    (hk7_0_3 j i k).Contains (fullFactor false 7 3 (quadraturePoint j.val (16*i.val+k.val))) := by
  simpa only [hk7_0_3,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using @momentPower_direct_full (power7 j i k) (mpower0_3 j i k) (quadraturePoint j.val (16*i.val+k.val)) 7 3 (power7_contains j i k) (mpower0_3_contains j i k)
end SharpPlanar.CachedData

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_LowBlock7_0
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
namespace hm7_1_0_3
lemma checked : cachedMomentRuleBox density1 hk7_0_3 = ans := by
  change (finSum (fun j => (finSum (fun i => chunk j i)).scale 1 6)) = ans
  simp_rw [sums_eq_g]
  decide +kernel
lemma contains : ans.Contains (fullMomentRule true false 7 3) := by
  rw [← checked]
  exact @cached_density_rule_contains_g density1 hk7_0_3 (tableDensity true) (fullFactor false 7 3) density1_contains_g hk7_0_3_contains
lemma realChecked : inflate (atomAnswer.add ans).re = realAnswer := by decide +kernel
lemma realContains : realAnswer.Contains (fullMoment true false 7 3) := by
  rw [← realChecked]
  exact fullMoment_contains atomContains_g contains (by norm_num) (by norm_num)
end hm7_1_0_3
end SharpPlanar.CachedData

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Bernstein7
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

namespace SharpPlanar.Bernstein7
open IntegerIntervals IntegerBasis Numerical CachedData
namespace N1_right
lemma t1_checked : ((hm7_1_0_3.realAnswer).add hm7_0_1_3.realAnswer).scale (1) 1=t1 := by decide +kernel
lemma t1_contains_g_oai : t1.Contains (sourcePower true 7 (1/1) 2 1) := by
  rw [← t1_checked]
  convert RBox.contains_scale_g (RBox.contains_add_g hm7_1_0_3.realContains hm7_0_1_3.realContains_g) (1) 1 (by norm_num) using 1
  all_goals try with_reducible_and_instances rfl
  norm_num [sourcePower,normalizedH]
end N1_right
end SharpPlanar.Bernstein7

end OAI
end

theorem solution : type_of% @OAI.SharpPlanar.Bernstein7.N1_right.t1_contains_g_oai := @OAI.SharpPlanar.Bernstein7.N1_right.t1_contains_g_oai
