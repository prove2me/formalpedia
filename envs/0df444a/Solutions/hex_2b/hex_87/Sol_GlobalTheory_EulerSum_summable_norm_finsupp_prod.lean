-- Prove2me | solution 1 for GlobalTheory.EulerSum.summable_norm_finsupp_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:55:51.958801+00:00
-- url     : https://prove2.me/submissions/f5b46fc1-65cb-4930-9d19-ac6315e966fa

import Mathlib
import Definitions.hex_66.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumTupleProdOfSummableNormComplex
import Definitions.hex_a9.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TsumExpNegAbsIntLtTop
import Definitions.hex_35.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProdTsumEqTsumIndicatorEnnreal
import Theorems.hex_a0.hex_40.Thm_GlobalTheory_EulerSum_prod_tsum_eq_tsum_indicator_ennreal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open scoped ENNReal
open GlobalTheory GlobalTheory.EulerSum
variable {I X : Type} [Zero X]
namespace GlobalTheory.EulerSum
theorem _root_.solution (f : I → X → ℂ) (hf0 : ∀ v, f v 0 = 1)
    (hsum : Summable fun p : I × {x : X // x ≠ 0} => ‖f p.1 p.2‖) :
    Summable fun l : I →₀ X => ‖l.prod f‖ := by
  classical
  have hP := (summable_prod_of_nonneg fun _ => norm_nonneg _).1 hsum
  let a : I → ℝ := fun v => ∑' x : {x : X // x ≠ 0}, ‖f v x‖
  have hA : Summable a := hP.2
  have ha0 : ∀ v, 0 ≤ a v := fun v => tsum_nonneg fun _ => norm_nonneg _
  let g : I → X → ℝ≥0∞ := fun v x => ENNReal.ofReal ‖f v x‖
  have hg0 : ∀ v, g v 0 = 1 := by intro v; simp [g, hf0 v]
  have hgv : ∀ v, ∑' x, g v x = ENNReal.ofReal (1 + a v) := by
    intro v
    rw [ENNReal.tsum_eq_add_tsum_ite 0, hg0, ENNReal.ofReal_add zero_le_one (ha0 v),
      ENNReal.ofReal_one, ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) (hP.1 v)]
    congr 1
    refine Eq.trans ?_ (tsum_subtype {x : X | x ≠ 0} (fun x => ENNReal.ofReal ‖f v x‖)).symm
    refine tsum_congr fun x => ?_
    by_cases hx : x = 0 <;> simp [hx, g]
  have hprod : ∀ l : I →₀ X, ENNReal.ofReal ‖l.prod f‖ = l.prod g := by
    intro l
    simp only [Finsupp.prod, norm_prod, g]
    exact ENNReal.ofReal_prod_of_nonneg fun _ _ => norm_nonneg _
  refine summable_of_sum_le (c := Real.exp (∑' v, a v)) (fun _ => norm_nonneg _) fun T => ?_
  have hS := prod_tsum_eq_tsum_indicator_ennreal g hg0 (T.biUnion Finsupp.support)
  rw [← ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le,
    ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
  calc ∑ l ∈ T, ENNReal.ofReal ‖l.prod f‖
      = ∑ l ∈ T, ({l : I →₀ X | l.support ⊆ T.biUnion Finsupp.support}.indicator
          (fun l => l.prod g) l) :=
        Finset.sum_congr rfl fun l hl => by
          rw [hprod, Set.indicator_of_mem (show l ∈ {l : I →₀ X | l.support ⊆ T.biUnion Finsupp.support}
            from Finset.subset_biUnion_of_mem Finsupp.support hl) (fun l : I →₀ X => l.prod g)]
    _ ≤ _ := ENNReal.sum_le_tsum T
    _ = ∏ v ∈ T.biUnion Finsupp.support, ∑' x, g v x := hS.symm
    _ = ENNReal.ofReal (∏ v ∈ T.biUnion Finsupp.support, (1 + a v)) := by
        rw [ENNReal.ofReal_prod_of_nonneg fun v _ => by linarith [ha0 v]]
        exact Finset.prod_congr rfl fun v _ => hgv v
    _ ≤ ENNReal.ofReal (Real.exp (∑' v, a v)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc ∏ v ∈ T.biUnion Finsupp.support, (1 + a v)
            ≤ ∏ v ∈ T.biUnion Finsupp.support, Real.exp (a v) :=
              Finset.prod_le_prod (fun v _ => by linarith [ha0 v])
                fun v _ => by linarith [Real.add_one_le_exp (a v)]
          _ = Real.exp (∑ v ∈ T.biUnion Finsupp.support, a v) := (Real.exp_sum _ _).symm
          _ ≤ Real.exp (∑' v, a v) := Real.exp_le_exp.2 (hA.sum_le_tsum _ (fun v _ => ha0 v))
end GlobalTheory.EulerSum
