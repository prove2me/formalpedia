-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.nonnegativeWalkWithPositiveStepDrifts
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:03:10.000073+00:00
-- url     : https://prove2.me/submissions/5c0d5d38-8075-4dd9-b005-9bbb55dfbe3b

import Theorems.hex_e8.hex_9e.Thm_Kyprianou_Ch07_Bridges_negativeStepMarginPositiveProbability
import Theorems.hex_58.hex_0b.Thm_Kyprianou_Ch07_Bridges_independentTailEventsRecur
import Theorems.hex_79.hex_8d.Thm_Kyprianou_Ch07_Bridges_recurringUniformDownwardDrops
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.Probability.Independence.ZeroOne
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal BigOperators Topology
set_option autoImplicit false

theorem solution {Omega : Type} [m0 : MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (S : Nat → Omega → Real) (hm : ∀ n, Measurable (S n))
    (hi : iIndepFun (fun i w => S (i+1) w-S i w) P)
    (hId : ∀ i, P.map (fun w => S (i+1) w-S i w) =
      P.map (fun w => S 1 w-S 0 w))
    (hNonneg : P {w | S 1 w-S 0 w<0}=0)
    (hPos : 0<P {w | 0<S 1 w-S 0 w}) :
    ∀ᵐ w ∂P, Tendsto (fun n : Nat => S n w) atTop atTop := by
  let D (i : Nat) (w : Omega) := S (i+1) w-S i w
  let m (i : Nat) := MeasurableSpace.comap (D i) (inferInstance : MeasurableSpace Real)
  have hmD (i : Nat) : Measurable (D i) := (hm _).sub (hm _)
  have hle (i : Nat) : m i ≤ m0 := (hmD i).comap_le
  have hNeg : 0<P {w | -D 0 w<0} := by simpa [D] using hPos
  obtain ⟨d,hd,hp⟩ := Kyprianou.Ch07.Bridges.negativeStepMarginPositiveProbability
    P (fun w => -D 0 w) hNeg
  let E (n : Nat) : Set Omega := {w | -D n w≤ -d}
  have hE (n : Nat) : MeasurableSet[⨆ i ≥ n, m i] (E n) := by
    have hm' : Measurable[⨆ i ≥ n, m i] (D n) :=
      Measurable.of_comap_le (le_iSup_of_le n (le_iSup_of_le le_rfl le_rfl))
    exact measurableSet_le hm'.neg measurable_const
  have hL (i : Nat) (V : Set Real) (hV : MeasurableSet V) :
      P (D i ⁻¹' V)=P (D 0 ⁻¹' V) := by
    rw [← Measure.map_apply (hmD i) hV,hId i,Measure.map_apply (hmD 0) hV]
  have hEp (n : Nat) : P (E 0)≤P (E n) := by
    apply le_of_eq
    exact (hL n {x:Real | -x≤ -d} (measurableSet_le measurable_id.neg measurable_const)).symm
  have hRec := Kyprianou.Ch07.Bridges.independentTailEventsRecur P m hle hi.iIndep E hE
    (P (E 0)) hp hEp
  have hNon (n : Nat) : ∀ᵐ w ∂P, 0≤D n w := by
    rw [ae_iff]
    have he := hL n (Iio (0:Real)) measurableSet_Iio
    change P {w | ¬ 0≤D n w}=0
    simp only [not_le]
    exact he.trans hNonneg
  rw [← ae_all_iff] at hNon
  filter_upwards [hRec,hNon] with w hw hn
  have hMono : Monotone (fun n : Nat => S n w) :=
    monotone_nat_of_le_succ (fun n => sub_nonneg.mp (hn n))
  have hdrop : Tendsto (fun n : Nat => -S n w) atTop atBot := by
    apply Kyprianou.Ch07.Bridges.recurringUniformDownwardDrops (fun n => -S n w) d hd
    intro N
    obtain ⟨n,hn',he⟩ := hw N
    refine ⟨n,hn',fun k hk => ?_⟩
    have h1 := hMono (Nat.succ_le_of_lt hk)
    change -D n w≤ -d at he
    dsimp [D] at he
    linarith
  apply tendsto_atTop.2
  intro b
  filter_upwards [tendsto_atBot.1 hdrop (-b)] with n hn'
  linarith
