-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.geometricLevyGridSignedEpochPairsV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T14:04:49.020531+00:00
-- url     : https://prove2.me/submissions/7b29aba9-ca8b-4ad5-a288-d9dbb3cff24f

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Function.Floor
import Theorems.hex_4c.hex_2a.Thm_Kyprianou_Ch06_geometricTimeRandomWalkSignedFactorsWithTies
import Theorems.hex_01.hex_a5.Thm_Kyprianou_Ch06_Bridges_gridLevyIncrementsAndClockIndependenceV2
import Theorems.hex_be.hex_3c.Thm_Kyprianou_Ch06_Bridges_exponentialStrictGridGeometricV2
import Mathlib.Probability.Independence.Basic
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Exact signed epoch-height independence and reversal for a positive mesh
of a general Lévy process, stopped strictly before an independent exponential
clock. Last maximum and first minimum are the complementary tie convention. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (e : Omega → NNReal) (he : Measurable e)
    (p : Real) (hp : 0 < p) (d : NNReal) (hd : 0 < d)
    (hExp : ∀ t : NNReal, P {w | t < e w} =
      ENNReal.ofReal (Real.exp (-p * (t : Real))))
    (hind : ∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set Real) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | e w ∈ B ∧ ∀ i, X (times i) w ∈ A i} =
        P {w | e w ∈ B} * P {w | ∀ i, X (times i) w ∈ A i}) :
    let S := fun n : Nat => X ((n : NNReal)*d)
    let Gamma := fun w => Nat.ceil ((e w : Real)/(d : Real))-1
    let high := fun w => sSup ((fun n : Nat => S n w) '' {n | n ≤ Gamma w})
    let low := fun w => sInf ((fun n : Nat => S n w) '' {n | n ≤ Gamma w})
    let G := fun w => sSup {n : Nat | n ≤ Gamma w ∧ S n w = high w}
    let D := fun w => sInf {n : Nat | n ≤ Gamma w ∧ S n w = low w}
    let pos := fun w => ((G w : Real)*(d : Real), S (G w) w)
    let neg := fun w => (((Gamma w-G w : Nat) : Real)*(d : Real),
      S (Gamma w) w-S (G w) w)
    let rev := fun w => ((D w : Real)*(d : Real), S (D w) w)
    Measurable pos ∧ Measurable neg ∧ Measurable rev ∧
      IndepFun pos neg P ∧ Measure.map neg P = Measure.map rev P := by
  dsimp only
  let S := fun n : Nat => X ((n : NNReal)*d)
  let H (t : NNReal) := Nat.ceil ((t : Real)/(d : Real))-1
  let Gamma := H ∘ e
  let q := Real.exp (-p * (d : Real))
  have hdR : 0 < (d : Real) := by exact_mod_cast hd
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos hp hdR])
  have hparam : 0 < 1-q ∧ 1-q < 1 := by constructor <;> linarith
  have hH : Measurable H :=
    (measurable_of_countable (fun n : Nat => n-1)).comp
      (Nat.measurable_ceil.comp ((measurable_id : Measurable (fun t : NNReal => t)).coe_nnreal_real.div_const (d : Real)))
  obtain ⟨hGamma,hGeo⟩ := Bridges.exponentialStrictGridGeometricV2 P e he p hp d hd hExp
  obtain ⟨hInc,hInd⟩ := Bridges.gridLevyIncrementsAndClockIndependenceV2
    P X hX e he H hH d hd hind
  have hGeo' (n : Nat) : P {w | Gamma w = n} =
      ENNReal.ofReal ((1-q)*(1-(1-q))^n) := by
    have h : 1-(1-q) = q := by ring
    rw [h]
    exact hGeo n
  have hzero : ∀ᵐ w ∂P, S 0 w = 0 := by
    simpa [S] using hX.2.1
  have h := geometricTimeRandomWalkSignedFactorsWithTies P S Gamma (1-q)
    hparam (fun n => hX.1 _) hGamma hzero hInc hGeo' hInd
  rcases h with ⟨hh,hl,hG,hD,hGf,hDf,hN,_,_,_,_,_,_,_,_,hI,hR,_⟩
  let high := fun w => sSup ((fun n : Nat => S n w) '' {n | n ≤ Gamma w})
  let low := fun w => sInf ((fun n : Nat => S n w) '' {n | n ≤ Gamma w})
  let G := fun w => sSup {n : Nat | n ≤ Gamma w ∧ S n w = high w}
  let D := fun w => sInf {n : Nat | n ≤ Gamma w ∧ S n w = low w}
  have hmS (n : Nat) : Measurable (S n) := hX.1 _
  have heval (a : Omega → Nat) (ha : Measurable a) :
      Measurable (fun w => S (a w) w) := by
    intro A hA
    have hset : {w | S (a w) w ∈ A} =
        ⋃ n : Nat, {w | a w = n} ∩ {w | S n w ∈ A} := by
      ext w
      simp only [mem_ofPred_eq,mem_iUnion,mem_inter_iff]
      exact ⟨fun hw => ⟨a w,rfl,hw⟩,fun ⟨n,hn,hw⟩ => hn ▸ hw⟩
    change MeasurableSet {w | S (a w) w ∈ A}
    rw [hset]
    exact MeasurableSet.iUnion fun n =>
      (measurableSet_eq_fun ha measurable_const).inter (hmS n hA)
  let U := fun w => (G w,S (G w) w)
  let V := fun w => (Gamma w-G w,S (Gamma w) w-S (G w) w)
  let W := fun w => (D w,S (D w) w)
  have hU : Measurable U := hG.prodMk (heval G hG)
  have hV : Measurable V := (hGamma.sub hG).prodMk ((heval Gamma hGamma).sub (heval G hG))
  have hW : Measurable W := hDf.prodMk (heval D hDf)
  let scale (z : Nat × Real) : Real × Real := ((z.1 : Real)*(d : Real),z.2)
  have hscale : Measurable scale :=
    ((measurable_of_countable (fun n : Nat => (n : Real)*(d : Real))).comp
      measurable_fst).prodMk measurable_snd
  refine ⟨hscale.comp hU,hscale.comp hV,hscale.comp hW,?_,?_⟩
  · apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
    intro A B hA hB
    exact hI (scale ⁻¹' A) (scale ⁻¹' B) (hscale hA) (hscale hB)
  · change Measure.map (scale ∘ V) P = Measure.map (scale ∘ W) P
    rw [← Measure.map_map hscale hV,← Measure.map_map hscale hW,hR]
