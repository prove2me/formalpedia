-- Prove2me | solution 1 for OAI.SharpPlanar.Residual1.contains1_1_g
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-09T04:07:44.781971+00:00
-- url     : https://prove2.me/submissions/837d5821-e331-4382-bafb-bc8371efca31

import Mathlib
import Definitions.hex_8d.hex_02.Def_OAIQ098G061
import Definitions.hex_4d.hex_d0.Def_OAIQ098G079
import Definitions.hex_f9.hex_f1.Def_OAIQ098G1504
import Definitions.hex_31.hex_a7.Def_OAIQ098G1657
import Definitions.hex_ef.hex_af.Def_OAIQ098G1682
import Definitions.hex_01.hex_f2.Def_OAIQ098G1691
import Definitions.hex_53.hex_df.Def_OAIQ098G1696
import Theorems.hex_b1.hex_09.Thm_OAI_SharpPlanar_CachedData_density0_contains_g
import Theorems.hex_62.hex_5b.Thm_OAI_SharpPlanar_CachedData_kernel1_0_eq_g
import Theorems.hex_70.hex_16.Thm_OAI_SharpPlanar_CachedData_tm0_1_0_atomContains_g
import Theorems.hex_14.hex_e3.Thm_OAI_SharpPlanar_CachedData_tm0_1_0_sums_eq_g
import Theorems.hex_86.hex_b7.Thm_OAI_SharpPlanar_CachedData_tm0_1_1_KContains_g
import Theorems.hex_2e.hex_ee.Thm_OAI_SharpPlanar_CachedData_trans1_contains_g
import Theorems.hex_95.hex_8b.Thm_OAI_SharpPlanar_D_0_g
import Theorems.hex_a6.hex_68.Thm_OAI_SharpPlanar_D_1_g
import Theorems.hex_87.hex_18.Thm_OAI_SharpPlanar_D_3_g
import Theorems.hex_ba.hex_5a.Thm_OAI_SharpPlanar_D_4_g
import Theorems.hex_10.hex_d3.Thm_OAI_SharpPlanar_D_7_g
import Theorems.hex_d7.hex_87.Thm_OAI_SharpPlanar_D_9_g
import Theorems.hex_e8.hex_8a.Thm_OAI_SharpPlanar_IntegerBasis_pointLambda_eq_g
import Theorems.hex_42.hex_df.Thm_OAI_SharpPlanar_IntegerGrid_gridRows_contains_g
import Theorems.hex_d8.hex_b9.Thm_OAI_SharpPlanar_IntegerIntervals_CBox_contains_add_g
import Theorems.hex_c1.hex_84.Thm_OAI_SharpPlanar_IntegerIntervals_CBox_contains_mul_g
import Theorems.hex_fe.hex_a4.Thm_OAI_SharpPlanar_IntegerIntervals_RBox_contains_add_g
import Theorems.hex_d2.hex_2e.Thm_OAI_SharpPlanar_IntegerIntervals_RBox_contains_mul_g
import Theorems.hex_79.hex_8f.Thm_OAI_SharpPlanar_IntegerIntervals_RBox_contains_rat_g
import Theorems.hex_ce.hex_45.Thm_OAI_SharpPlanar_IntegerIntervals_RBox_contains_scale_g
import Theorems.hex_75.hex_a7.Thm_OAI_SharpPlanar_IntegerIntervals_RBox_neg_contains_g
import Theorems.hex_07.hex_ac.Thm_OAI_SharpPlanar_IntegerIntervals_bBounds_contains_g
import Theorems.hex_a1.hex_6d.Thm_OAI_SharpPlanar_IntegerIntervals_piBounds_contains_g
import Theorems.hex_ac.hex_f6.Thm_OAI_SharpPlanar_Numerical_inflate_contains_g
import Theorems.hex_4e.hex_58.Thm_OAI_SharpPlanar_Numerical_qiBox_contains_g
import Theorems.hex_1d.hex_90.Thm_OAI_SharpPlanar_cached_density_rule_contains_g
import Theorems.hex_00.hex_8c.Thm_OAI_SharpPlanar_complexLambda_ofReal_g
import Theorems.hex_c3.hex_79.Thm_OAI_SharpPlanar_complexZ_ofReal_g
import Theorems.hex_ad.hex_6d.Thm_OAI_SharpPlanar_tableMomentK_eq_g
import Theorems.hex_30.hex_f2.Thm_OAI_SharpPlanar_tableResidual_apply_g
import Theorems.hex_15.hex_8d.Thm_OAI_SharpPlanar_table_range_mass_g
import Theorems.hex_0d.hex_d9.Thm_OAI_SharpPlanar_transformedMoment_rule_error_g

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
lemma kernel1_0_contains (j : Fin 6) (i k : Fin 16) :
    (kernel1_0 j i k).Contains (lambda (quadraturePoint j.val (16*i.val+k.val))*
      Complex.exp (Complex.I*Real.pi*z (quadraturePoint j.val (16*i.val+k.val))*(1:ℕ))*
      (if false then Complex.I*Real.pi*z (quadraturePoint j.val (16*i.val+k.val)) else 1)) := by
  rw [← kernel1_0_eq_g]
  unfold kernel1_0Expr
  have hl := (gridRows_contains_g j i k).2.1
  rw [pointLambda_eq_g] at hl
  have hh := CBox.contains_mul_g hl (trans1_contains_g j i k)
  simpa only [Bool.false_eq_true,ite_false, if_false,mul_one] using hh
end SharpPlanar.CachedData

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
lemma transformed_factor_zero_contains {a : CBox} {t : ℝ} {m : ℕ}
    (ha : a.Contains (lambda t*Complex.exp (Complex.I*Real.pi*z t*m))) :
    a.Contains (complexTransformedFactor m 1 0 t) := by
  simpa only [complexTransformedFactor,complexZ_ofReal_g,complexLambda_ofReal_g,pow_zero,
    Nat.factorial_zero,Nat.cast_one,div_one,mul_one,Complex.ofReal_natCast] using ha
end SharpPlanar

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_NodeIntervals
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar
open IntegerIntervals IntegerBasis IntegerGrid
namespace Numerical

lemma dSmall_contains : dSmall.Contains (Real.pi*(3+2*b)/18) := by
  have hb := RBox.contains_add_g (RBox.contains_rat_g 3 1 (by norm_num))
    (RBox.contains_scale_g bBounds_contains_g 2 1 (by norm_num))
  convert RBox.contains_scale_g (RBox.contains_mul_g piBounds_contains_g hb) 1 18 (by norm_num) using 1 <;> first | (with_reducible_and_instances rfl) | (norm_num [qSmall,qLarge,dSmall,dOther,dBase,b] <;> ring)
lemma dOther_contains : dOther.Contains (Real.pi*(3-2*b)/18) := by
  have hb := RBox.contains_add_g (RBox.contains_rat_g 3 1 (by norm_num))
    (RBox.contains_scale_g bBounds_contains_g (-2) 1 (by norm_num))
  convert RBox.contains_scale_g (RBox.contains_mul_g piBounds_contains_g hb) 1 18 (by norm_num) using 1 <;> first | (with_reducible_and_instances rfl) | (norm_num [qSmall,qLarge,dSmall,dOther,dBase,b] <;> ring)
lemma dBase_contains : dBase.Contains (7*Real.pi*b/9) := by
  convert RBox.contains_scale_g (RBox.contains_mul_g piBounds_contains_g bBounds_contains_g) 7 9 (by norm_num) using 1 <;> first | (with_reducible_and_instances rfl) | (norm_num [qSmall,qLarge,dSmall,dOther,dBase,b] <;> ring)

lemma dBox_contains (n : ℕ) (hn : n%12 ∈ residues) : (dBox n).Contains (D n) := by
  have hh : D n = D (n%12) := by simp [D]
  rw [hh]
  simp only [residues,Finset.mem_insert,Finset.mem_singleton] at hn
  rcases hn with hn|hn|hn|hn|hn|hn
  · simpa [D_0_g,hn,dBox,neg_mul,neg_div] using RBox.neg_contains_g dBase_contains
  · simpa [D_1_g,hn,dBox] using dSmall_contains
  · simpa [D_3_g,hn,dBox,neg_mul,neg_div] using RBox.neg_contains_g dSmall_contains
  · simpa [D_4_g,hn,dBox] using dBase_contains
  · simpa [D_7_g,hn,dBox,neg_mul,neg_div] using RBox.neg_contains_g dOther_contains
  · simpa [D_9_g,hn,dBox] using dOther_contains

end Numerical
end SharpPlanar

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_TableMomentsBase
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Certified quadrature and atomic bounds for the Gaussian moments -/

namespace SharpPlanar
open IntegerIntervals IntegerBasis IntegerGrid Numerical
open scoped BigOperators

lemma tableMoment_error (a : Bool) {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 100) (ell : ℕ) :
    ‖tableMomentIntegral a m ell-tableMomentRule a m ell‖ < 1/10^22 :=
  transformedMoment_rule_error_g _ _ (table_range_mass_g a) hm0 hm1 (by norm_num) ell

lemma table_kernel_zero_contains {box : CBox} {t : ℝ} {m : ℕ}
    (ha : box.Contains ((lambda t * Complex.exp (Complex.I*Real.pi*z t*m))*1)) :
    box.Contains (complexTransformedFactor m 1 0 t) := by
  exact transformed_factor_zero_contains (by simpa only [mul_one] using ha)
lemma table_kernel_one_contains {box : CBox} {t : ℝ} {m : ℕ}
    (ha : box.Contains ((lambda t * Complex.exp (Complex.I*Real.pi*z t*m))*(Complex.I*Real.pi*z t))) :
    box.Contains (complexTransformedFactor m 1 1 t) := by
  simpa only [complexTransformedFactor,complexZ_ofReal_g,complexLambda_ofReal_g,pow_one,
    Nat.factorial_one,Nat.cast_one,div_one,Complex.ofReal_one,mul_one,Complex.ofReal_natCast] using ha


lemma tableMomentK_contains {a : Bool} {m : ℝ} {ell : ℕ} {ab rb : CBox}
    (ha : ab.Contains (tableMomentAtom a m ell))
    (hr : rb.Contains (tableMomentRule a m ell)) (hm0 : 0 ≤ m) (hm1 : m ≤ 100) :
    (inflate (ab.add rb).re).Contains (tableMomentK a m ell) := by
  apply inflate_contains_g (CBox.contains_add_g ha hr).1
  unfold tableMomentK
  have he := (Complex.abs_re_le_norm (tableMomentIntegral a m ell-tableMomentRule a m ell)).trans_lt
    (tableMoment_error a hm0 hm1 ell)
  simpa only [Complex.add_re,Complex.sub_re,add_sub_add_left_eq_sub] using he
end SharpPlanar

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_TableRuleBridge
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Interval bounds for the transformed Gaussian quadrature rule -/

namespace SharpPlanar
open IntegerIntervals IntegerBasis IntegerGrid Numerical
lemma tableRule_contains_bridge (a : Bool) (m : ℕ) (b : Bool)
    {c k : Fin 6 → Fin 16 → Fin 16 → CBox}
    (hc : ∀ j i v, (c j i v).Contains ((fejerWeight (16*i.val+v.val):ℂ)*
      tableDensity a j.val (quadraturePoint j.val (16*i.val+v.val))))
    (hk : ∀ j i v, (k j i v).Contains
      (lambda (quadraturePoint j.val (16*i.val+v.val))*
      Complex.exp (Complex.I*Real.pi*z (quadraturePoint j.val (16*i.val+v.val))*m)*
      (if b then Complex.I*Real.pi*z (quadraturePoint j.val (16*i.val+v.val)) else 1))) :
    (cachedMomentRuleBox c k).Contains (tableMomentRule a m (if b then 1 else 0)) := by
  apply cached_density_rule_contains_g hc
  intro j i v
  cases b
  · exact table_kernel_zero_contains (hk j i v)
  · exact table_kernel_one_contains (hk j i v)
end SharpPlanar

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_TableMoments1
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
namespace tm0_1_0
lemma checked : cachedMomentRuleBox density0 kernel1_0 = ans := by
  change (finSum (fun j => (finSum (fun i => chunk j i)).scale 1 6)) = ans
  simp_rw [sums_eq_g]
  decide +kernel
lemma contains : ans.Contains (tableMomentRule false 1 0) := by
  rw [← checked]
  simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Bool.false_eq_true,ite_false, if_false,ite_true, if_true] using @tableRule_contains_bridge false 1 false density0 kernel1_0
    density0_contains_g kernel1_0_contains
lemma realChecked : inflate (atomAnswer.add ans).re = realAnswer := by decide +kernel
lemma KContains : realAnswer.Contains (tableMomentK false 1 0) := by
  rw [← realChecked]
  exact tableMomentK_contains atomContains_g contains (by norm_num) (by norm_num)
end tm0_1_0

end SharpPlanar.CachedData

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_ResidualBase
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Residuals of the cardinal interpolation equations

The finite coefficient families have small residuals in the exact interpolation equations.
-/

namespace SharpPlanar
open Numerical IntegerIntervals
lemma tableResidual_deriv (a : Bool) (n : Node) :
    tableResidual a (n,true)=(tableD a n.val:ℝ)+
      (if a=false ∧ n.val=1 then 1 else 0)+
      (tableMomentK (!a) n.val 1-D n.val*tableMomentK (!a) n.val 0)/(Q n.val) := by
  rw [tableResidual_apply_g]
  simp only [transformedJets,ite_true, if_true,and_true,tableMomentK_eq_g,
    Nat.factorial_zero,Nat.factorial_one,Nat.cast_one,div_one]
  ring
end SharpPlanar

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Residual1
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

namespace SharpPlanar.Residual1
open IntegerIntervals IntegerBasis Numerical CachedData
lemma contains1_1_g_oai : box1_1.Contains (tableResidual true (node,true)) := by
  rw [tableResidual_deriv]
  have hv := RBox.contains_rat_g (4107732082) 10000000000 (by norm_num)
  have hq := qiBox_contains_g 1 (by norm_num [residues])
  have hd := dBox_contains 1 (by norm_num [residues])
  have hh := RBox.contains_add_g hv (RBox.contains_mul_g (RBox.contains_add_g tm0_1_1.KContains_g (RBox.neg_contains_g (RBox.contains_mul_g hd tm0_1_0.KContains))) hq)
  convert hh using 1 <;> first | (with_reducible_and_instances rfl) | (norm_num [box1_1,node,tableC,tableD,tableRaw,div_eq_mul_inv,sub_eq_add_neg])
end SharpPlanar.Residual1

end OAI
end

theorem solution : type_of% @OAI.SharpPlanar.Residual1.contains1_1_g_oai := @OAI.SharpPlanar.Residual1.contains1_1_g_oai
