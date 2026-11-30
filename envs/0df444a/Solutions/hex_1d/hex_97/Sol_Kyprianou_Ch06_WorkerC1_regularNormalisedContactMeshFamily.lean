-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.regularNormalisedContactMeshFamily
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T23:44:32.989128+00:00
-- url     : https://prove2.me/submissions/55524ee5-115c-435e-a9b3-1fb189fc58d8

import Theorems.hex_ae.hex_7d.Thm_Kyprianou_Ch06_WorkerC1_regularMaximumContactsAccumulateAtZero
import Theorems.hex_09.hex_13.Thm_Kyprianou_Ch06_WorkerC1_delayedContactInGivenFiltration
import Theorems.hex_1a.hex_65.Thm_Kyprianou_Ch06_randomStrictDelayedContactStoppingTime
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Topology.Order.IsLUB
import Mathlib.Tactic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06


open Set ProbabilityTheory
open scoped Topology

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F ∧ IsRightContinuousFiltration F)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real)
      (B : Set Omega),
      (∀ i, MeasurableSet (A i)) →
      @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k,
          X (s + times i) omega - X s omega ∈ A i)} =
      P B *
        P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (hRegular : IsRegularFor P X 0 (Set.Ici 0)) :
    ∃ (d c : Nat → NNReal) (T : Nat → Nat → Omega → WithTop NNReal),
      (∀ n, 0 < d n) ∧ Tendsto d atTop (nhds 0) ∧
      (∀ n, 0 < c n) ∧ Tendsto c atTop (nhds 0) ∧
      (∀ n w, T n 0 w = 0) ∧
      (∀ n i w, T n (i+1) w =
        sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
          {r | T n i w + (d n : WithTop NNReal) < (r : WithTop NNReal) ∧
            r ∈ MaximumContactTimes X w})) ∧
      (∀ n i, IsStopTime F (T n i)) ∧
      (∀ n, c n = (1 - ∫ w, (if T n 1 w = ⊤ then 0 else
        Real.exp (-(((T n 1 w).untopD 0 : NNReal) : Real))) ∂P).toNNReal) := by
  classical
  obtain ⟨d,_,hd,hlim⟩ := exists_seq_strictAnti_tendsto (0 : NNReal)
  let T (n : Nat) (i : Nat) : Omega → WithTop NNReal :=
    Nat.rec (fun _ => 0) (fun _ prev w =>
      sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
        {r | prev w + (d n : WithTop NNReal) < (r : WithTop NNReal) ∧
          r ∈ MaximumContactTimes X w})) i
  have hRec (n i : Nat) (w : Omega) :
      T n (i+1) w = sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
        {r | T n i w + (d n : WithTop NNReal) < (r : WithTop NNReal) ∧
          r ∈ MaximumContactTimes X w}) := rfl
  have hC (a : NNReal) : IsStopTime F (fun w =>
      sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | a ≤ t ∧ t ∈ MaximumContactTimes X w})) :=
    (WorkerC1.delayedContactInGivenFiltration P F X hX hF.1 hComplete hAdapted a).1
  have hAdd (A : Omega → WithTop NNReal) (hA : IsStopTime F A) (a : NNReal) :
      IsStopTime F (fun w => A w + (a : WithTop NNReal)) := by
    intro t
    by_cases ha : a ≤ t
    · have he : {w | A w + (a : WithTop NNReal) ≤ (t : WithTop NNReal)} =
          {w | A w ≤ ((t-a : NNReal) : WithTop NNReal)} := by
        ext w
        by_cases hw : A w = ⊤
        · simp only [hw,WithTop.top_add,Set.mem_setOf_eq]
          constructor <;> intro h <;> exact (WithTop.not_top_le_coe _ h).elim
        · obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hw
          simp only [← hu,← WithTop.coe_add,WithTop.coe_le_coe,Set.mem_setOf_eq]
          exact le_tsub_iff_right ha |>.symm
      rw [he]
      exact hF.1.1 (tsub_le_self) _ (hA (t-a))
    · have he : {w | A w + (a : WithTop NNReal) ≤ (t : WithTop NNReal)} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro w hw
        have hh : (a : WithTop NNReal) ≤ A w + (a : WithTop NNReal) :=
          le_add_of_nonneg_left (show 0 ≤ A w from by
            cases h : A w using WithTop.recTopCoe with
            | top => exact le_top
            | coe u => exact WithTop.coe_le_coe.mpr zero_le)
        exact ha (WithTop.coe_le_coe.mp (hh.trans hw))
      rw [he]
      exact @MeasurableSet.empty Omega (F t)
  have hStop (n i : Nat) : IsStopTime F (T n i) := by
    induction i with
    | zero =>
      intro t
      have he : {w : Omega | T n 0 w ≤ (t : WithTop NNReal)} = univ := by
        ext w
        simp only [T,Set.mem_setOf_eq,Set.mem_univ,iff_true]
        exact WithTop.coe_le_coe.mpr zero_le
      rw [he]
      exact MeasurableSet.univ
    | succ i ih =>
      exact randomStrictDelayedContactStoppingTime F hF.1 hF.2
        (MaximumContactTimes X) hC (fun w => T n i w + (d n : WithTop NNReal))
        (hAdd (T n i) ih (d n))
  have hM (n i : Nat) : Measurable (T n i) := by
    apply measurable_of_Iic
    intro t
    cases t using WithTop.recTopCoe with
    | top => simp
    | coe t => exact hF.1.2 t _ (hStop n i t)
  let f (n : Nat) (w : Omega) : Real :=
    @ite Real (T n 1 w = ⊤) ((T n 1 w).decidableEq ⊤) 0 (Real.exp (-(((T n 1 w).untopD 0 : NNReal) : Real)))
  have hfm (n : Nat) : Measurable (f n) := by
    have hE : MeasurableSet {w | T n 1 w = ⊤} :=
      measurableSet_eq_fun (hM n 1) measurable_const
    have hExp : Measurable (fun w => Real.exp (-(((T n 1 w).untopD 0 : NNReal) : Real))) :=
      (measurable_coe_nnreal_real.comp ((WithTop.measurable_untopD 0).comp (hM n 1))).neg.exp
    exact Measurable.ite hE measurable_const hExp
  have hfn (n : Nat) (w : Omega) : 0 ≤ f n w := by
    change 0 ≤ @ite Real (T n 1 w = ⊤) ((T n 1 w).decidableEq ⊤) 0 _
    rcases Classical.em (T n 1 w = ⊤) with h | h
    · rw [if_pos h]
    · rw [if_neg h]
      exact Real.exp_nonneg _
  have hfb (n : Nat) (w : Omega) : f n w ≤ Real.exp (-(d n : Real)) := by
    rcases Classical.em (T n 1 w = ⊤) with hw | hw
    · simp [f,hw,Real.exp_nonneg]
    · obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hw
      have hle : (d n : WithTop NNReal) ≤ T n 1 w := by
        rw [show T n 1 w = _ from hRec n 0 w]
        apply le_sInf
        rintro _ ⟨r,hr,rfl⟩
        exact (show (d n : WithTop NNReal) < (r : WithTop NNReal) by simpa only [show T n 0 w = (0 : WithTop NNReal) from rfl,zero_add] using hr.1).le
      have hdu := WithTop.coe_le_coe.mp (hle.trans_eq hu.symm)
      simp only [f,hw,if_false,← hu,WithTop.untopD_coe]
      exact Real.exp_le_exp.mpr (neg_le_neg (by exact_mod_cast hdu))
  have hfb1 (n : Nat) (w : Omega) : f n w ≤ 1 :=
    (hfb n w).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (show (0 : Real) ≤ (d n : Real) from (d n).2)))
  have hInt (n : Nat) : Integrable (f n) P :=
    (integrable_const (1 : Real)).mono' (hfm n).aestronglyMeasurable
      (Eventually.of_forall fun w => by rw [Real.norm_eq_abs,abs_of_nonneg (hfn n w)]; exact hfb1 n w)
  have hLT (n : Nat) : (∫ w, f n w ∂P) < 1 := by
    have hle := integral_mono (hInt n) (integrable_const (Real.exp (-(d n : Real)))) (hfb n)
    rw [integral_const,probReal_univ,one_smul] at hle
    exact hle.trans_lt (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by exact_mod_cast hd n)))
  have hG := WorkerC1.regularMaximumContactsAccumulateAtZero P X hX hRegular
  have hflim : ∀ᵐ w ∂P, Tendsto (fun n => f n w) atTop (nhds 1) := by
    filter_upwards [hG] with w hw
    have hsmall (e : NNReal) (he : 0 < e) :
        ∀ᶠ n in atTop, T n 1 w ≠ ⊤ ∧ (T n 1 w).untopD 0 < e := by
      obtain ⟨r,hr,hre,hC⟩ := hw e he
      filter_upwards [(tendsto_order.mp hlim).2 r hr] with n hn
      have hle : T n 1 w ≤ (r : WithTop NNReal) := by
        rw [show T n 1 w = _ from hRec n 0 w]
        apply sInf_le
        refine ⟨r,⟨?_,hC⟩,rfl⟩
        simpa only [show T n 0 w = (0 : WithTop NNReal) from rfl,zero_add] using (WithTop.coe_lt_coe.mpr hn)
      have hf := ne_top_of_le_ne_top WithTop.coe_ne_top hle
      obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hf
      exact ⟨hf,by rw [← hu,WithTop.untopD_coe]; exact (WithTop.coe_le_coe.mp (hu.trans_le hle)).trans_lt hre⟩
    have ht : Tendsto (fun n => (T n 1 w).untopD 0) atTop (nhds 0) := by
      apply tendsto_order.mpr
      refine ⟨fun a ha => (not_lt_of_ge zero_le ha).elim,fun a ha => (hsmall a ha).mono fun _ h => h.2⟩
    have hExp : Tendsto (fun n => Real.exp (-(((T n 1 w).untopD 0 : NNReal) : Real))) atTop (nhds 1) := by
      simpa [Function.comp_def] using (Real.continuous_exp.continuousAt.tendsto.comp ((NNReal.continuous_coe.continuousAt.tendsto.comp ht).neg))
    apply hExp.congr'
    exact (hsmall 1 zero_lt_one).mono fun n hn => by simp [f,hn.1]
  have hIntegral := tendsto_integral_of_dominated_convergence (fun _ : Omega => (1 : Real))
    (fun n => (hfm n).aestronglyMeasurable) (integrable_const 1)
    (fun n => Eventually.of_forall fun w => by rw [Real.norm_eq_abs,abs_of_nonneg (hfn n w)]; exact hfb1 n w)
    hflim
  have hIntegral' : Tendsto (fun n => ∫ w, f n w ∂P) atTop (nhds 1) := by
    simpa only [integral_const,probReal_univ,one_smul] using hIntegral
  let c (n : Nat) : NNReal := (1 - ∫ w, f n w ∂P).toNNReal
  have hc (n : Nat) : 0 < c n := Real.toNNReal_pos.mpr (sub_pos.mpr (hLT n))
  have hcl : Tendsto c atTop (nhds 0) := by
    have hh : Tendsto (fun n => 1 - ∫ w, f n w ∂P) atTop (nhds (1-1 : Real)) :=
      tendsto_const_nhds.sub hIntegral'
    simpa [c,Function.comp_def] using (continuous_real_toNNReal.tendsto (1-1 : Real)).comp hh
  exact ⟨d,c,T,hd,hlim,hc,hcl,fun _ _ => rfl,hRec,hStop,fun n => by unfold c f; rfl⟩
