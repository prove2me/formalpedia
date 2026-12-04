-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.G3.norm_le_ramification_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:57:17.477708+00:00
-- url     : https://prove2.me/submissions/4ea49968-3eca-43f1-aabf-2a715efe08a5

import Mathlib
import Definitions.hex_48.hex_e5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_TeichmullerCongruence
import Definitions.hex_98.hex_48.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_FrobeniusNormBounds_ResiduePadicIntegersToIntegers
import Theorems.hex_8d.hex_57.Thm_GlobalTheory_CompanionTheory_TensOne_hv
import Theorems.hex_80.hex_53.Thm_GlobalTheory_Retract_isIntegral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.G3
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.Pb.G3
theorem _root_.solution [FiniteDimensional ℚ_[l] K] (x : K) (hx : ‖(x : PadicAlgCl l)‖ < 1) :
    ‖(x : PadicAlgCl l)‖ ≤ (l : ℝ) ^ (-(1 : ℝ) / Module.finrank ℚ_[l] K) := by
  set z : PadicAlgCl l := (x : PadicAlgCl l) with hzdef
  have hl1 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  by_cases hz : z = 0
  · rw [hz, norm_zero]; exact Real.rpow_nonneg (by positivity) _
  have hint : IsIntegral ℚ_[l] z := Algebra.IsIntegral.isIntegral z
  have hmin : minpoly ℚ_[l] z = minpoly ℚ_[l] x := minpoly.algebraMap_eq (algebraMap K (PadicAlgCl l)).injective x
  have hdle : (minpoly ℚ_[l] z).natDegree ≤ Module.finrank ℚ_[l] K := hmin ▸ minpoly.natDegree_le x
  have hdpos : 0 < (minpoly ℚ_[l] z).natDegree := minpoly.natDegree_pos hint
  have ha0 : (minpoly ℚ_[l] z).coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hint hz
  have hnorm : ‖z‖ = ‖(minpoly ℚ_[l] z).coeff 0‖ ^ (1 / ((minpoly ℚ_[l] z).natDegree : ℝ)) :=
    spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow ℚ_[l] (PadicAlgCl l) z
  set d := (minpoly ℚ_[l] z).natDegree
  set a := ‖(minpoly ℚ_[l] z).coeff 0‖
  have hd : (0 : ℝ) < d := by exact_mod_cast hdpos
  have ha0' : 0 ≤ a := norm_nonneg _
  have ha1 : a < 1 := by
    by_contra h
    push Not at h
    have : 1 ≤ a ^ (1 / (d : ℝ)) := Real.one_le_rpow h (by positivity)
    rw [← hnorm] at this
    exact absurd hx (not_lt.2 this)
  have hal : a ≤ (l : ℝ) ^ (-(1 : ℝ)) := by
    have hv := Padic.norm_eq_zpow_neg_valuation ha0
    change a = _ at hv
    rw [hv] at ha1 ⊢
    have hlt : -((minpoly ℚ_[l] z).coeff 0).valuation < 0 := by
      by_contra h; push Not at h
      exact absurd ha1 (not_lt.2 (one_le_zpow₀ hl1.le h))
    rw [Real.rpow_neg_one, ← zpow_neg_one]
    exact zpow_le_zpow_right₀ hl1.le (by omega)
  rw [hnorm]
  calc a ^ (1 / (d : ℝ)) ≤ ((l : ℝ) ^ (-(1 : ℝ))) ^ (1 / (d : ℝ)) :=
        Real.rpow_le_rpow ha0' hal (by positivity)
    _ = (l : ℝ) ^ (-(1 : ℝ) / d) := by
        rw [← Real.rpow_mul (by positivity)]; ring_nf
    _ ≤ (l : ℝ) ^ (-(1 : ℝ) / Module.finrank ℚ_[l] K) := by
        apply Real.rpow_le_rpow_of_exponent_le hl1.le
        have hD : (d : ℝ) ≤ Module.finrank ℚ_[l] K := by exact_mod_cast hdle
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact one_div_le_one_div_of_le hd hD
end CrystallineSemistableComparison.Pb.G3
