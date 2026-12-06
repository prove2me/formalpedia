-- Prove2me | solution 1 for GlobalTheory.MomT.CosetSum.charsum
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:53:11.844719+00:00
-- url     : https://prove2.me/submissions/a255fcc9-1af7-4c11-a8b9-f9d9d21fa532

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_35.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeisenbergCocycleFormIntegralSelfDualStatement
import Definitions.hex_d8.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexEqOfSelfDualAlternatingStatement
import Definitions.hex_67.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeylHeisenbergOperatorCalculusRationalStatement
import Definitions.hex_3f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PeriodLatticeHalfLatticeInclusionsSplitPrimeStatement
import Definitions.hex_14.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PerLatticeFactsStatement
import Definitions.hex_d0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLiftHalfLatticeRationalStatement
import Definitions.hex_74.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraicNumbersPadicPlacesFactsStatement
import Definitions.hex_7c.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AddSubgroupRepsExistenceCardSumStatement
import Definitions.hex_63.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaMovedCosetIndicatorVacuumShapeStatement
import Definitions.hex_f2.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MomentsTranslateRationalPointUnitDenominatorStatement
import Definitions.hex_5a.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MomentsCosetSum
import Theorems.hex_25.hex_96.Thm_GlobalTheory_T_addSubgroup_reps_existence_card_sum
import Theorems.hex_1a.hex_c9.Thm_GlobalTheory_T_weylHeisenbergOperator_calculus_rational
import Theorems.hex_e4.hex_ea.Thm_P2M_GlobalTheory_MomT_CosetSum_Wx_sum__63155c2c5229
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.CosetSum
variable {X : Fields} (A : Amb X) {a b : ℕ}
theorem solution (e : VCx X.Tau a b → ℂ) (M B Z C B' : AddSubgroup (HomE X.E a b)) [DecidablePred (· ∈ B')]
    (hfix : ∀ y ∈ M, Wx A y e = e)
    (hCM : C ≤ M) (hCZ : ∀ j ∈ C, j ∈ Z → j ∈ B) (hB : ∀ x ∈ B, ∀ y ∈ B, ∃ n : ℤ, imH A x y = n)
    (hB' : ∀ y, y ∈ B' ↔ y ∈ B ∧ ∀ c ∈ C, ∃ n : ℤ, imH A c y = n) (J R : Finset (HomE X.E a b)) (hJ : IsReps Z C J)
    (hR : ∀ y ∈ R, y ∈ B) (z : VCx X.Tau a b) :
    ∑ j ∈ J, Wx A (-j) (fun z => ∑ y ∈ R, Wx A y e z) z = J.card * ∑ y ∈ R.filter (· ∈ B'), Wx A y e z := by
  obtain ⟨-, h2, -, h4, h5, h6, -⟩ := GlobalTheory.T.weylHeisenbergOperator_calculus_rational X A a b
  have e1 : ∀ j ∈ J, Wx A (-j) (fun z => ∑ y ∈ R, Wx A y e z) z = ∑ y ∈ R, brkE A y (-j) * Wx A y e z := by
    intro j hj
    rw [Wx_sum']
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [h2, hfix _ (neg_mem (hCM (hJ.1 j hj)))]
  rw [Finset.sum_congr rfl e1, Finset.sum_comm, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [← Finset.sum_mul]
  obtain ⟨c1, c2⟩ := (GlobalTheory.T.addSubgroup_reps_existence_card_sum (HomE X.E a b)).2.2.2.1 ℂ Z C J (fun j => brkE A y (-j)) hJ
    (fun u _ v _ => by
      simp only [h5]
      rw [neg_add, (h4 _ _ _).2.2.1, ← Complex.exp_add]
      congr 1; push_cast; ring)
    (fun u hu hZ => (h6 _ _).2 (hB _ (neg_mem (hCZ u hu hZ)) y (hR y hy)))
  split_ifs with h
  · rw [c1 fun u hu => (h6 _ _).2 (((hB' y).1 h).2 _ (neg_mem hu))]
  · rw [c2, zero_mul, mul_zero]
    intro h'
    refine h ((hB' y).2 ⟨hR y hy, fun c hc => (h6 _ _).1 ?_⟩)
    simpa using h' (-c) (neg_mem hc)
