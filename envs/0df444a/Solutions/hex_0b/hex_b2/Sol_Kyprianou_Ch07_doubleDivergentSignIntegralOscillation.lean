-- Prove2me | solution 1 for Kyprianou.Ch07.doubleDivergentSignIntegralOscillation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:12:04.677154+00:00
-- url     : https://prove2.me/submissions/aa5c0652-4c4f-4b39-9b70-f4cbc607053c

import Theorems.hex_24.hex_12.Thm_Kyprianou_Ch07_Bridges_levyMeshIncrementAndShiftLaws
import Theorems.hex_d6.hex_9d.Thm_Kyprianou_Ch07_Bridges_boundedAboveWalkWithNegativeStepDrifts
import Theorems.hex_36.hex_a1.Thm_Kyprianou_Ch07_Bridges_nonnegativeWalkWithPositiveStepDrifts
import Theorems.hex_02.hex_19.Thm_Kyprianou_Ch07_Bridges_negativeMeshDriftImpliesContinuousDrift
import Theorems.hex_cc.hex_01.Thm_Kyprianou_Ch07_Bridges_negativeDriftImpliesFiniteSignIntegral
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Theorems.hex_ce.hex_03.Thm_Kyprianou_Ch07_signIntegralReflect
import Definitions.hex_a9.hex_ac.Def_Kyprianou_Ch07_DriftOscillationObservables
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hPlusInfinite : Kyprianou.Ch07.nonnegativeSignIntegral P X = ⊤)
    (hMinusInfinite : Kyprianou.Ch07.nonpositiveSignIntegral P X = ⊤)
    (hNontrivial : Kyprianou.Ch07.IsNontrivialLevyProcess P X) :
    Kyprianou.Ch07.OscillatesAtInfinity P X := by
  obtain ⟨h,hNZ⟩ := hNontrivial
  have hh : 0 < h := by
    by_contra! hn
    have hz : h=0 := le_antisymm hn bot_le
    subst h
    exact hNZ (measure_eq_zero_iff_ae_notMem.2 (hX.2.1.mono fun w hw => by simpa using hw))
  have hUnbounded (U : NNReal → Omega → Real) (hU : Kyprianou.Ch06.IsRealLevyProcess P U)
      (hPlus : Kyprianou.Ch07.nonnegativeSignIntegral P U = ⊤)
      (hNonzero : P {w | U h w ≠ 0} ≠ 0) :
      P {w | BddAbove (range (fun k : Nat => U ((k:NNReal)*h) w))} = 0 := by
    let S (n : Nat) := U ((n:NNReal)*h)
    have hm (n : Nat) : Measurable (S n) := hU.1 _
    have hz : ∀ᵐ w ∂P, S 0 w=0 := by simpa [S] using hU.2.1
    obtain ⟨hi,hId,hShift⟩ := Kyprianou.Ch07.Bridges.levyMeshIncrementAndShiftLaws P U hU h
    have hIID i := (hId i).trans (hId 0).symm
    have hDnz : 0 < P {w | S 1 w-S 0 w ≠ 0} := by
      apply pos_iff_ne_zero.mpr
      have he : P {w | S 1 w-S 0 w ≠ 0} = P {w | U h w ≠ 0} := by
        apply measure_congr
        filter_upwards [hU.2.1] with w hw
        change (S 1 w-S 0 w ≠ 0) = (U h w ≠ 0)
        simp [S,hw]
      rw [he]
      exact hNonzero
    by_contra hn
    have hbdd : 0 < P {w | BddAbove (range (fun k : Nat => S k w))} := pos_iff_ne_zero.mpr hn
    by_cases hneg : 0 < P {w | S 1 w-S 0 w < 0}
    · have hs := Kyprianou.Ch07.Bridges.boundedAboveWalkWithNegativeStepDrifts
        P S hm hz hi hIID hShift hneg hbdd
      have hd := Kyprianou.Ch07.Bridges.negativeMeshDriftImpliesContinuousDrift P U hU h hh hs
      have hfin := Kyprianou.Ch07.Bridges.negativeDriftImpliesFiniteSignIntegral P U hU hd
      rw [hPlus] at hfin
      exact (lt_irrefl _) hfin
    · have hn0 : P {w | S 1 w-S 0 w < 0}=0 := le_antisymm (le_of_not_gt hneg) bot_le
      have hpos : 0 < P {w | 0 < S 1 w-S 0 w} := by
        by_contra hp
        have hp0 : P {w | 0 < S 1 w-S 0 w}=0 := le_antisymm (le_of_not_gt hp) bot_le
        have he : {w | S 1 w-S 0 w ≠ 0} =
            {w | S 1 w-S 0 w < 0} ∪ {w | 0 < S 1 w-S 0 w} := by
          ext w
          exact ne_iff_lt_or_gt
        have hle := measure_union_le (μ:=P) {w | S 1 w-S 0 w < 0} {w | 0 < S 1 w-S 0 w}
        rw [hn0,hp0,zero_add,← he] at hle
        exact hDnz.not_ge hle
      have hs := Kyprianou.Ch07.Bridges.nonnegativeWalkWithPositiveStepDrifts
        P S hm hi hIID hn0 hpos
      have hb0 : P {w | BddAbove (range (fun k : Nat => S k w))}=0 := by
        rw [measure_eq_zero_iff_ae_notMem]
        filter_upwards [hs] with w hw
        rintro ⟨b,hb⟩
        obtain ⟨N,hN⟩ := eventually_atTop.1 (tendsto_atTop.1 hw (b+1))
        have hx := hb (mem_range_self N)
        have hy := hN N le_rfl
        linarith
      exact hbdd.ne' hb0
  have hp := hUnbounded X hX hPlusInfinite hNZ
  let Y (t : NNReal) (w : Omega) := -X t w
  have hY := Kyprianou.Ch07.realLevyProcessNegation P X hX
  have hYPlus : Kyprianou.Ch07.nonnegativeSignIntegral P Y=⊤ := by
    rw [show Kyprianou.Ch07.nonnegativeSignIntegral P Y =
        Kyprianou.Ch07.nonpositiveSignIntegral P X from Kyprianou.Ch07.signIntegralReflect P X]
    exact hMinusInfinite
  have hYNZ : P {w | Y h w ≠ 0} ≠ 0 := by simpa [Y] using hNZ
  have hn := hUnbounded Y hY hYPlus hYNZ
  have hLate (s : Nat → Real) (hun : ¬ BddAbove (range s)) (M : Real) (N : Nat) :
      ∃ n : Nat, N ≤ n ∧ M ≤ s n := by
    by_contra! hb
    apply hun
    refine ⟨max M (∑ i ∈ Finset.range N, |s i|),?_⟩
    rintro y ⟨n,rfl⟩
    by_cases hN : N ≤ n
    · exact (hb n hN).le.trans (le_max_left _ _)
    · exact (le_abs_self _).trans ((Finset.single_le_sum
        (fun i _ => abs_nonneg (s i)) (Finset.mem_range.mpr (lt_of_not_ge hN))).trans (le_max_right _ _))
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hp,measure_eq_zero_iff_ae_notMem.1 hn] with w hpu hnu
  have hhr : 0 < (h:Real) := by exact_mod_cast hh
  have hTime (T : NNReal) : ∃ N : Nat, T ≤ (N:NNReal)*h := by
    obtain ⟨N,hN⟩ := exists_nat_ge ((T:Real)/(h:Real))
    exact ⟨N,by exact_mod_cast (div_le_iff₀ hhr).mp hN⟩
  constructor
  · intro M T
    obtain ⟨N,hN⟩ := hTime T
    obtain ⟨n,hn',hx⟩ := hLate _ hpu M N
    exact ⟨(n:NNReal)*h,hN.trans (by gcongr),hx⟩
  · intro M T
    obtain ⟨N,hN⟩ := hTime T
    obtain ⟨n,hn',hx⟩ := hLate _ hnu M N
    refine ⟨(n:NNReal)*h,hN.trans (by gcongr),?_⟩
    change M ≤ -X ((n:NNReal)*h) w at hx
    linarith
