-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.negativeMeshDriftImpliesContinuousDrift
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:08:23.913457+00:00
-- url     : https://prove2.me/submissions/ced179c7-5fc7-4be6-a6dd-7a9f22b67dfd

import Theorems.hex_dd.hex_b0.Thm_Kyprianou_Ch07_Bridges_boundedTimeResidualUniformHalf
import Theorems.hex_54.hex_62.Thm_Kyprianou_Ch07_Bridges_countableVariableEndpointCrossingBound
import Theorems.hex_c0.hex_90.Thm_Kyprianou_Ch04_exercise46DenseRightCrossingWitnessV1
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (h : NNReal) (hh : 0<h)
    (hS : ∀ᵐ w ∂P, Tendsto (fun n : Nat => X ((n:NNReal)*h) w) atTop atBot) :
    ∀ᵐ w ∂P, Tendsto (fun t : NNReal => X t w) atTop atBot := by
  obtain ⟨K,hK,hGood⟩ := Kyprianou.Ch07.Bridges.boundedTimeResidualUniformHalf P X hX h
  let j (t : NNReal) := Nat.ceil ((t:Real)/(h:Real))
  let v (t : NNReal) := (j t:NNReal)*h
  have hhr : 0<(h:Real) := by exact_mod_cast hh
  have hv (t : NNReal) : t≤v t := by
    have he := (div_le_iff₀ hhr).1 (Nat.le_ceil ((t:Real)/(h:Real)))
    exact_mod_cast he
  have hgap (t : NNReal) : v t-t≤h := by
    apply tsub_le_iff_right.mpr
    have he := Nat.ceil_lt_add_one (div_nonneg t.coe_nonneg h.coe_nonneg)
    have h1 := mul_lt_mul_of_pos_right he hhr
    have h2 : ((j t:Nat):Real)*(h:Real)≤(h:Real)+(t:Real) := by
      dsimp [j]
      rw [add_mul,div_mul_cancel₀ _ hhr.ne',one_mul] at h1
      linarith
    exact_mod_cast h2
  let q := TopologicalSpace.denseSeq NNReal
  have hD : Dense (range q) := TopologicalSpace.denseRange_denseSeq NNReal
  have hEach (k : Nat) : ∀ᵐ w ∂P, ∃ N : Nat, ∀ i : Nat,
      (N:NNReal)*h≤q i → X (q i) w≤ -(k:Real) := by
    let A (N : Nat) : Set Omega := {w | ∃ i : Nat,
      (N:NNReal)*h≤q i ∧ -(k:Real)<X (q i) w}
    let B (N : Nat) : Set Omega := {w | ∃ m : Nat,
      N ≤ m ∧ -(k:Real)-K<X ((m:NNReal)*h) w}
    have hAm (N : Nat) : MeasurableSet (A N) := by
      rw [show A N=⋃ i : Nat, if (N:NNReal)*h≤q i
        then {w | -(k:Real)<X (q i) w} else ∅ by ext w; simp [A] <;> aesop]
      apply MeasurableSet.iUnion
      intro i
      split_ifs
      · exact measurableSet_lt measurable_const (hX.1 _)
      · exact MeasurableSet.empty
    have hBm (N : Nat) : MeasurableSet (B N) := by
      rw [show B N=⋃ m : Nat, if N ≤ m then {w | -(k:Real)-K<X ((m:NNReal)*h) w}
        else ∅ by ext w; simp [B] <;> aesop]
      apply MeasurableSet.iUnion
      intro m
      split_ifs
      · exact measurableSet_lt measurable_const (hX.1 _)
      · exact MeasurableSet.empty
    have hAntiA : Antitone A := by
      intro N M hNM w hw
      obtain ⟨i,hi,hx⟩ := hw
      refine ⟨i,?_,hx⟩
      calc
        (N:NNReal)*h ≤ (M:NNReal)*h := by gcongr
        _ ≤ q i := hi
    have hAntiB : Antitone B := by
      intro N M hNM w hw
      obtain ⟨m,hm,hx⟩ := hw
      exact ⟨m,hNM.trans hm,hx⟩
    have hBound (N : Nat) : P (A N)*(1/2:ENNReal)≤P (B N) := by
      let r (i : Nat) := max ((N:NNReal)*h) (q i)
      have hc := Kyprianou.Ch07.Bridges.countableVariableEndpointCrossingBound
        P X hX K (-(k:Real)-K) r v hv (fun t => hGood t (v t) (hv t) (hgap t))
      have h1 : A N⊆{w | ∃ i : Nat, -(k:Real)-K+K<X (r i) w} := by
        rintro w ⟨i,hi,hx⟩
        refine ⟨i,?_⟩
        dsimp [r]
        rw [max_eq_right hi,sub_add_cancel]
        exact hx
      have h2 : {w | ∃ i : Nat, -(k:Real)-K<X (v (r i)) w}⊆B N := by
        rintro w ⟨i,hi⟩
        refine ⟨j (r i),?_,hi⟩
        have hm : (N:NNReal)*h≤v (r i) := (le_max_left _ _).trans (hv (r i))
        change (N:NNReal)*h≤(j (r i):NNReal)*h at hm
        exact_mod_cast (le_of_mul_le_mul_right hm hh)
      calc
        P (A N)*(1/2:ENNReal) ≤ P {w | ∃ i : Nat, -(k:Real)-K+K<X (r i) w}*(1/2:ENNReal) := by
          gcongr
        _ ≤ _ := hc.trans (measure_mono h2)
    have hB0 : P (⋂ N : Nat,B N)=0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hS] with w hw
      obtain ⟨N,hN⟩ := eventually_atTop.1 (tendsto_atBot.1 hw (-(k:Real)-K))
      intro hw'
      obtain ⟨m,hm,hx⟩ := mem_iInter.1 hw' N
      exact (not_lt_of_ge (hN m hm)) hx
    have hlimA := tendsto_measure_iInter_atTop (μ:=P) (fun n => (hAm n).nullMeasurableSet)
      hAntiA ⟨0,measure_ne_top _ _⟩
    have hlimB := tendsto_measure_iInter_atTop (μ:=P) (fun n => (hBm n).nullMeasurableSet)
      hAntiB ⟨0,measure_ne_top _ _⟩
    rw [hB0] at hlimB
    have hlimA' := ENNReal.Tendsto.mul_const (b:=(1/2:ENNReal)) hlimA (Or.inr (by norm_num))
    have hle := le_of_tendsto_of_tendsto' hlimA' hlimB hBound
    have hA0 : P (⋂ N : Nat,A N)=0 := by
      have he : P (⋂ N : Nat,A N)*(1/2:ENNReal)=0 := le_antisymm hle bot_le
      exact (mul_eq_zero.mp he).resolve_right (by norm_num)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hA0] with w hw
    simp only [mem_iInter,not_forall] at hw
    obtain ⟨N,hN⟩ := hw
    refine ⟨N,fun i hi => ?_⟩
    apply le_of_not_gt
    intro hx
    exact hN ⟨i,hi,hx⟩
  rw [← ae_all_iff] at hEach
  filter_upwards [hEach,hX.2.2.2.2] with w hw hRC
  apply tendsto_atBot.2
  intro b
  obtain ⟨k,hk⟩ := exists_nat_ge (-b)
  obtain ⟨N,hN⟩ := hw k
  filter_upwards [eventually_ge_atTop ((N:NNReal)*h)] with t ht
  have hle : X t w≤ -(k:Real) := by
    apply le_of_not_gt
    intro hcross
    obtain ⟨r,hr,htr,_,hxr⟩ := Kyprianou.Ch04.exercise46DenseRightCrossingWitnessV1
      (range q) hD (fun u => X u w) t (t+1) (by simp) (hRC t).1 (-(k:Real)) hcross
    obtain ⟨i,rfl⟩ := hr
    exact (not_lt_of_ge (hN i (ht.trans htr.le))) hxr
  linarith
