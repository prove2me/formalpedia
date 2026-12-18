-- Prove2me | solution 1 for InfoGen.HighProb.lemma_B_1
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T00:31:33.179863+00:00
-- url     : https://prove2.me/submissions/85321624-2c9a-43fd-ba9b-c8b44fb96c95

import Mathlib
import Definitions.hex_61.hex_ee.Def_InfoGen_HighProb_Setting

open MeasureTheory ProbabilityTheory InformationTheory LearnStability.Characterization
open scoped ENNReal NNReal
open InfoGen.HighProb
noncomputable section
open scoped ProbabilityTheory
open InfoGen.Expected
namespace ParallelInfo
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

lemma pair (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (R S : Measure Y) [IsProbabilityMeasure R] [IsProbabilityMeasure S] :
    klDiv (P.prod R) (Q.prod S) ≤ klDiv P Q + klDiv R S := by
  have a := klDiv_compProd_eq_add P Q (Kernel.const X R) (Kernel.const X S)
  have b := klDiv_compProd_left R S (Kernel.const Y P)
  simp only [Measure.compProd_const] at a b
  rw [a]
  apply add_le_add le_rfl
  simpa only [Measure.prod_swap,b] using klDiv_map_le (R.prod P) (S.prod P) measurable_swap

def copies (P : Measure X) (m : ℕ) := Measure.pi (fun _ : Fin m => P)

instance (P : Measure X) [IsProbabilityMeasure P] (m : ℕ) :
    IsProbabilityMeasure (copies P m) := by unfold copies;infer_instance

lemma tensor (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (m : ℕ) :
    klDiv (copies P m) (copies Q m) ≤ m * klDiv P Q := by
  induction m with
  | zero =>
    have h : copies P 0 = copies Q 0 := by
      unfold copies
      apply Measure.pi_eq
      intro s _
      rw [Measure.pi_pi];simp
    rw [h,klDiv_eq_zero_iff.mpr rfl]
    exact bot_le
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => X) 0
    have h (R : Measure X) [IsProbabilityMeasure R] :
        (R.prod (copies R m)).map e.symm = copies R (m+1) :=
      (MeasurePreserving.symm e (measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => R) 0)).map_eq
    rw [← h P,← h Q]
    refine (klDiv_map_le _ _ e.symm.measurable).trans ((pair _ _ _ _).trans ?_)
    rw [Nat.cast_succ,add_mul,one_mul,add_comm]
    exact add_le_add ih le_rfl

def join (m : ℕ) (p : (Fin m → X) × (Fin m → Y)) := fun i => (p.1 i,p.2 i)
def splitRows (m : ℕ) (p : Fin m → X × Y) := ((fun i => (p i).1),fun i => (p i).2)

lemma unpair (P : Measure X) (Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (m : ℕ) :
    (copies (P.prod Q) m).map (splitRows m) = (copies P m).prod (copies Q m) := by
  have jm : Measurable (join (X:=X) (Y:=Y) m) := by unfold join; fun_prop
  have sm : Measurable (splitRows (X:=X) (Y:=Y) m) := by unfold splitRows;fun_prop
  have eq : copies (P.prod Q) m = ((copies P m).prod (copies Q m)).map (join m) := by
    apply Measure.pi_eq
    intro s hs
    rw [Measure.map_apply jm (MeasurableSet.univ_pi hs), Measure.prod_apply ((MeasurableSet.univ_pi hs).preimage jm)]
    let F := fun i x => Q (Prod.mk x ⁻¹' s i)
    have fm (i) : Measurable (F i) := measurable_measure_prodMk_left (hs i)
    have eq (x : Fin m → X) : copies Q m (Prod.mk x ⁻¹' (join m ⁻¹' Set.univ.pi s)) =
        ∏ i, F i (x i) := by
      rw [show Prod.mk x ⁻¹' (join m ⁻¹' Set.univ.pi s) = Set.univ.pi (fun i => Prod.mk (x i) ⁻¹' s i) by
        ext y; simp [Set.mem_pi,join],copies,Measure.pi_pi]
    simp_rw [eq]
    rw [copies,lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ (fun i (x : Fin m → X) => F i (x i))
      (iIndepFun_pi (μ:=fun _ : Fin m => P) (X:=F) (fun i => (fm i).aemeasurable))
      (fun i => (fm i).comp (measurable_pi_apply i))]
    apply Finset.prod_congr rfl
    intro i _
    rw [Measure.prod_apply (hs i)]
    have pr := measurePreserving_eval (fun _ : Fin m => P) i
    exact (lintegral_map (fm i) pr.measurable).symm.trans (by rw [pr.map_eq])
  rw [eq,Measure.map_map sm jm]
  exact Measure.map_id

lemma applyCopies (P : Measure X) [IsProbabilityMeasure P] (f : X → Y)
    (hf : Measurable f) (m : ℕ) :
    (copies P m).map (fun x i => f (x i)) = copies (P.map f) m := by
  have : IsProbabilityMeasure (P.map f) := Measure.isProbabilityMeasure_map hf.aemeasurable
  exact Measure.pi_map_pi (μ:=fun _ : Fin m => P) (f:=fun _ => f) (fun _ => hf.aemeasurable)

lemma splitKL (R : Measure (X × Y)) [IsProbabilityMeasure R] (m : ℕ) :
    mutualInfo ((copies R m).map (splitRows m)) ≤ m * mutualInfo R := by
  have sm : Measurable (splitRows (X:=X) (Y:=Y) m) := by unfold splitRows;fun_prop
  have fst : ((copies R m).map (splitRows m)).fst = copies R.fst m := by
    rw [Measure.fst,Measure.map_map measurable_fst sm]
    exact applyCopies R Prod.fst measurable_fst m
  have snd : ((copies R m).map (splitRows m)).snd = copies R.snd m := by
    rw [Measure.snd,Measure.map_map measurable_snd sm]
    exact applyCopies R Prod.snd measurable_snd m
  unfold mutualInfo
  rw [fst,snd,← unpair]
  exact (klDiv_map_le _ _ sm).trans (tensor _ _ m)

end ParallelInfo
open ParallelInfo

open scoped ProbabilityTheory
namespace RiskLaw
variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W] {n : ℕ}
def obs (ℓ : W → Z → ℝ) (p : (Fin n → Z) × W) := (empRiskVec ℓ p.1,p.2)
lemma om (ℓ : W → Z → ℝ) (hℓ : Measurable (Function.uncurry ℓ)) :
    Measurable (obs (n:=n) ℓ) := by
  refine Measurable.prodMk (measurable_pi_lambda _ fun w => ?_) measurable_snd
  change Measurable (fun p : (Fin n → Z) × W => (∑ j, ℓ w (p.1 j))/n)
  apply Measurable.div_const
  exact Finset.measurable_sum _ fun j _ =>
    hℓ.comp (measurable_const.prodMk ((measurable_pi_apply j).comp measurable_fst))
end RiskLaw
open RiskLaw

theorem solution {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μ : Measure Z) [IsProbabilityMeasure μ] (n : ℕ)
    (ℓ : W → Z → ℝ) (hℓ : Measurable (Function.uncurry ℓ)) (hℓ0 : ∀ w z, 0 ≤ ℓ w z)
    (κ : Kernel (Fin n → Z) W) [IsMarkovKernel κ]
    (m : ℕ) (ε : ℝ) (hε0 : 0 ≤ ε) (hε : lambdaInfo ℓ μ κ ≤ ENNReal.ofReal ε) :
    InfoGen.Expected.mutualInfo ((parallelLaw μ κ m).map
        (fun p => ((fun t => empRiskVec ℓ (p t).1), (fun t => (p t).2)))) ≤
      ENNReal.ofReal (m * ε) := by
  let P := sampleLaw μ n
  have pp : IsProbabilityMeasure P := by unfold P sampleLaw;infer_instance
  let J := P ⊗ₘ κ
  have jp : IsProbabilityMeasure J := by unfold J;infer_instance
  let f := obs (n:=n) ℓ
  have fm : Measurable f := om ℓ hℓ
  have rp : IsProbabilityMeasure (J.map f) := Measure.isProbabilityMeasure_map fm.aemeasurable
  have sm : Measurable (splitRows (X:=W → ℝ) (Y:=W) m) := by unfold splitRows;fun_prop
  have r := splitKL (J.map f) m
  rw [← applyCopies J f fm,Measure.map_map sm (by fun_prop)] at r
  refine r.trans ?_
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]
  exact mul_le_mul_of_nonneg_left hε bot_le

end
