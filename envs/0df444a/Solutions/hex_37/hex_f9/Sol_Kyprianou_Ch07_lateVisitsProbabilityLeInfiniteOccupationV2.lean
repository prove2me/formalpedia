-- Prove2me | solution 1 for Kyprianou.Ch07.lateVisitsProbabilityLeInfiniteOccupationV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T16:29:12.86716+00:00
-- url     : https://prove2.me/submissions/014fe95e-b2c4-4382-a365-3ad20ae5f0e9

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_50.hex_4c.Def_Kyprianou_Ch07_TransienceAndRecurrence
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.GiryMonad
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Theorems.hex_95.hex_37.Thm_Kyprianou_Ch07_levyLateVisitSmallBallTailBoundsV2
open MeasureTheory Filter Set
open scoped ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 600000
open Kyprianou.Ch07

theorem solution
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    P {w | ∀ T : NNReal, ∃ t ≥ T, |X t w| < a} ≤
      P {w | occupationTime X b w = ⊤} := by
  have measurableOccupationMeasureVersionV2
      {Ω : Type} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (X : NNReal → Ω → ℝ)
      (hX : Kyprianou.Ch06.IsRealLevyProcess P X) (b : ℝ) :
      let K (w : Ω) := volume.withDensity
        (fun t : ℝ => if |X t.toNNReal w| < b then 1 else 0)
      AEMeasurable K P ∧
        (∀ᵐ w ∂P, ∀ n : ℕ, K w (Ico 0 (n : ℝ)) < ⊤) ∧
        (∀ w, K w (Ici 0) = occupationTime X b w) := by
    obtain ⟨E, hE, hEa⟩ := Kyprianou.Ch02.measurableUniversalRightTimeEvaluationV1
    let f (z : Ω × ℝ) := E ((fun t => X t z.1), z.2.toNNReal)
    have hf : Measurable f :=
      hE.comp (((measurable_pi_lambda _ hX.1).comp measurable_fst).prodMk
        (measurable_real_toNNReal.comp measurable_snd))
    let g (z : Ω × ℝ) : ENNReal := if |f z| < b then 1 else 0
    have hg : Measurable g := measurable_const.ite (measurableSet_lt hf.abs measurable_const) measurable_const
    let K' (w : Ω) := volume.withDensity (fun t => g (w,t))
    have hK : Measurable K' := by
      apply Measure.measurable_of_measurable_coe
      intro B hB
      have he (w : Ω) : K' w B = ∫⁻ t in B, g (w,t) := withDensity_apply _ hB
      simp only [he]
      exact Measurable.lintegral_prod_right (f := fun w t => g (w,t)) (ν := volume.restrict B) hg
    dsimp only
    refine ⟨hK.aemeasurable.congr ?_, ?_, ?_⟩
    · filter_upwards [hX.2.2.2.2] with w hw
      have heq : (fun t : ℝ => g (w,t)) =
          (fun t : ℝ => if |X t.toNNReal w| < b then (1 : ENNReal) else 0) := by
        funext t
        have he : f (w,t) = X t.toNNReal w := hEa (fun u => X u w) (fun u => (hw u).1) t.toNNReal
        simp [g, he]
      exact congrArg (fun f : ℝ → ENNReal => volume.withDensity f) heq
    · filter_upwards [] with w
      intro n
      rw [withDensity_apply _ measurableSet_Ico]
      have hle : (fun t : ℝ => if |X t.toNNReal w| < b then (1 : ENNReal) else 0) ≤
          (fun _ : ℝ => (1 : ENNReal)) := by
        intro t
        change (if |X t.toNNReal w| < b then (1 : ENNReal) else 0) ≤ 1
        split <;> simp
      calc
        _ ≤ ∫⁻ _t in Ico (0 : ℝ) (n : ℝ), (1 : ENNReal) := lintegral_mono hle
        _ < ⊤ := by
          rw [lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ,
            univ_inter, Real.volume_Ico]
          exact ENNReal.ofReal_lt_top
    · intro w
      exact withDensity_apply _ measurableSet_Ici
  have tailRewardThresholdBoundsInfiniteMassV2
      {Ω : Type} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (K : Ω → Measure ℝ) (hK : AEMeasurable K P)
      (hpre : ∀ᵐ w ∂P, ∀ n : ℕ, K w (Ico (0 : ℝ) (n : ℝ)) < ⊤)
      (q c : ENNReal) (hc : 0 < c)
      (h : ∀ n : ℕ, q ≤ P {w | c ≤ K w (Ici (n : ℝ))}) :
      q ≤ P {w | K w (Ici (0 : ℝ)) = ⊤} := by
    let A (n : ℕ) : Set Ω := {w | c ≤ K w (Ici (n : ℝ))}
    have hanti : Antitone A := by
      intro n m hnm w hw
      have hnm' : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
      exact hw.trans (measure_mono (Ici_subset_Ici.mpr hnm'))
    have hAm (n : ℕ) : NullMeasurableSet (A n) P := by
      have hm := (Measure.measurable_coe (s := Ici (n : ℝ)) measurableSet_Ici).comp_aemeasurable hK
      exact hm.nullMeasurable measurableSet_Ici
    have hh : q ≤ P (⋂ n, A n) := by
      rw [hanti.measure_iInter hAm ⟨0, measure_ne_top _ _⟩]
      exact le_iInf h
    have heq : (⋂ n, A n) =ᵐ[P] {w | K w (Ici (0 : ℝ)) = ⊤} := by
      filter_upwards [hpre] with w hw
      change (w ∈ ⋂ n, A n) = (K w (Ici (0 : ℝ)) = ⊤)
      simp only [Set.mem_iInter]
      apply propext
      constructor
      · intro hC
        by_contra ht
        let I (n : ℕ) : Set ℝ := Ici (n : ℝ)
        have ha : Antitone I := by
          intro n m hnm
          exact Ici_subset_Ici.mpr (by exact_mod_cast hnm)
        have hz : (⋂ n, I n) = ∅ := by
          ext t
          simp only [Set.mem_iInter,Set.mem_empty_iff_false,iff_false]
          intro h'
          obtain ⟨n, hn⟩ := exists_nat_gt t
          exact (not_le_of_gt hn) (h' n)
        have hh' := ha.measure_iInter (μ := K w)
          (fun n => measurableSet_Ici.nullMeasurableSet)
          ⟨0, by simpa [I] using ht⟩
        rw [hz, measure_empty] at hh'
        have hle : c ≤ ⨅ n, K w (I n) := le_iInf hC
        exact (not_le_of_gt hc) (hh'.symm ▸ hle)
      · intro htop n
        by_contra hn
        have hfin : K w (Ici (n : ℝ)) < ⊤ :=
          (lt_of_not_ge hn).trans_le le_top
        have hu : Ico (0 : ℝ) (n : ℝ) ∪ Ici (n : ℝ) = Ici (0 : ℝ) := by
          ext t
          have hw' : (0 : ℝ) ≤ (n : ℝ) := by positivity
          simp only [Set.mem_union,Set.mem_Ico,Set.mem_Ici]
          constructor
          · rintro (⟨h0, _⟩ | hn')
            · exact h0
            · exact hw'.trans hn'
          · intro h0
            exact (lt_or_ge t (n : ℝ)).imp (fun hlt => ⟨h0, hlt⟩) id
        have hle := measure_union_le (μ := K w) (Ico (0 : ℝ) (n : ℝ)) (Ici (n : ℝ))
        rw [hu, htop] at hle
        exact (not_le_of_gt (ENNReal.add_lt_top.mpr ⟨hw n,hfin⟩)) hle
    exact hh.trans_eq (measure_congr heq)
  let K (w : Ω) := volume.withDensity (fun t : ℝ =>
    if |X t.toNNReal w| < b then (1 : ENNReal) else 0)
  let A : Set Ω := {w | ∀ T : NNReal, ∃ t ≥ T, |X t w| < a}
  obtain ⟨hm, hfin, hval⟩ := measurableOccupationMeasureVersionV2 P X hX b
  obtain ⟨p, δ, hsup, hδ, h⟩ := levyLateVisitSmallBallTailBoundsV2 P X hX a b ha hab
  have hP (j : ℕ) : p j * P A ≤ P {w | occupationTime X b w = ⊤} := by
    have hK (k : ℕ) : p j * P A ≤ P {w | (δ j : ENNReal) ≤ K w (Ici (k : ℝ))} := by
      have hle : P A ≤ P {w | ∃ t : NNReal, (k : NNReal) ≤ t ∧ |X t w| < a} :=
        measure_mono (fun w hw => hw (k : NNReal))
      have hb := (mul_le_mul' le_rfl hle).trans (h j k)
      simpa only [K, withDensity_apply _ measurableSet_Ici] using hb
    have hbound := tailRewardThresholdBoundsInfiniteMassV2 P K hm hfin (p j * P A)
      (δ j : ENNReal) (by exact_mod_cast hδ j) hK
    have hv (w : Ω) : K w (Ici 0) = occupationTime X b w := hval w
    simpa only [hv] using hbound
  have hh : (⨆ j : ℕ, p j * P A) ≤ P {w | occupationTime X b w = ⊤} := iSup_le hP
  rw [← ENNReal.iSup_mul, hsup, one_mul] at hh
  exact hh


