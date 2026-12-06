-- Prove2me | solution 1 for Kyprianou.Ch09.admissibleStoppedGainUpperV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T18:32:23.473993+00:00
-- url     : https://prove2.me/submissions/6d8271d7-87f9-4676-86d2-b1e01063e01d

import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Exp
import Theorems.hex_df.hex_bc.Thm_Kyprianou_Ch09_boundedRightContinuousSupermartingaleStoppingV1
import Theorems.hex_d3.hex_96.Thm_Kyprianou_Ch09_boundedAEStoppedEvaluationV1
import Theorems.hex_b1.hex_47.Thm_Kyprianou_Ch09_nonnegativeLimitExpectationLeV1

open MeasureTheory Filter Set Topology
open scoped NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → ℝ) (G v : ℝ → ℝ) (x q : ℝ)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ) (terminal : Ω → ℝ)
    (hXm : ∀ t, AEMeasurable (X t) P)
    (hXr : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (hG : Measurable G) (hGn : ∀ z, 0 ≤ G z) (hdom : ∀ z, G z ≤ v z)
    (hTer : ∀ᵐ w ∂P, Tendsto (fun t : ℝ≥0 => Real.exp (-q*(t:ℝ)) * G (x+X t w))
      atTop (𝓝 (terminal w)))
    (hVr : ∀ᵐ w ∂P, ∀ t : ℝ≥0,
      ContinuousWithinAt (fun s : ℝ≥0 => Real.exp (-q*(s:ℝ))*v (x+X s w)) (Ici t) t)
    (hV : Supermartingale (fun (t : ℝ≥0) w => Real.exp (-q*(t:ℝ))*v (x+X t w)) F P) :
    let g (w : Ω) := match τ w with
      | ⊤ => terminal w
      | (t : ℝ≥0) => Real.exp (-q*(t:ℝ))*G (x+X t w)
    Integrable g P ∧ (∫ w, g w ∂P) ≤ ∫ w, Real.exp (-q*(0:ℝ))*v (x+X 0 w) ∂P := by
  intro g
  let Z := fun (t : ℝ≥0) w => Real.exp (-q*(t:ℝ))*v (x+X t w)
  let u (n : ℕ) (w : Ω) : ℝ≥0 :=
    WithTop.recTopCoe (C := fun _ => ℝ≥0) (n : ℝ≥0) (fun s => min s n) (τ w)
  let gN (n : ℕ) (w : Ω) := Real.exp (-q*(u n w:ℝ))*G (x+X (u n w) w)
  have hz (t : ℝ≥0) (w : Ω) : 0 ≤ Z t w :=
    mul_nonneg (Real.exp_nonneg _) ((hGn _).trans (hdom _))
  have hUC (n : ℕ) (w : Ω) : (u n w : WithTop ℝ≥0) = min (τ w) (n : ℝ≥0) := by
    cases ht : τ w with
    | top => simp [u,ht]
    | coe s =>
      dsimp [u]
      rw [ht]
      exact WithTop.coe_min _ _
  have hu (n : ℕ) : IsStoppingTime F (fun w => (u n w : WithTop ℝ≥0)) := by
    rw [show (fun w => (u n w : WithTop ℝ≥0)) = fun w => min (τ w) (n : ℝ≥0) from funext (hUC n)]
    exact hτ.min (isStoppingTime_const F _)
  have hb (n : ℕ) (w : Ω) : u n w ≤ n := by
    apply WithTop.coe_le_coe.mp
    rw [hUC]
    exact min_le_right _ _
  have hNpos (n : ℕ) (w : Ω) : 0 ≤ gN n w := mul_nonneg (Real.exp_nonneg _) (hGn _)
  have hN (n : ℕ) : Integrable (gN n) P ∧
      (∫ w, gN n w ∂P) ≤ ∫ w, Z 0 w ∂P := by
    obtain ⟨hi,he⟩ := Kyprianou.Ch09.boundedRightContinuousSupermartingaleStoppingV1
      P F Z hV hz hVr (u n) (hu n) n (hb n)
    have hVcap : ∀ w, gN n w ≤ Z (u n w) w :=
      fun w => mul_le_mul_of_nonneg_left (hdom _) (Real.exp_nonneg _)
    have ht : AEMeasurable (fun w => (u n w : ℝ)) P :=
      Kyprianou.Ch09.boundedAEStoppedEvaluationV1 P F (fun (s : ℝ≥0) (_ : Ω) => (s : ℝ))
        (fun _ => aemeasurable_const)
        (Eventually.of_forall fun _ _ => NNReal.continuous_coe.continuousWithinAt)
        (u n) (hu n) n (hb n)
    have hXm' := Kyprianou.Ch09.boundedAEStoppedEvaluationV1 P F X hXm hXr (u n) (hu n) n (hb n)
    have hgN : AEMeasurable (gN n) P := by
      exact ((Real.continuous_exp.measurable.comp_aemeasurable (aemeasurable_const.mul ht)).mul
        (hG.comp_aemeasurable (aemeasurable_const.add hXm')))
    have hgi : Integrable (gN n) P :=
      hi.mono' hgN.aestronglyMeasurable (Eventually.of_forall fun w => by
        rw [Real.norm_of_nonneg (hNpos n w)]
        exact hVcap w)
    exact ⟨hgi, (integral_mono hgi hi hVcap).trans he⟩
  have htN : Tendsto (fun n : ℕ => (n : ℝ≥0)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hGlim : ∀ᵐ w ∂P, Tendsto (fun n => gN n w) atTop (𝓝 (g w)) := by
    filter_upwards [hTer] with w hw
    cases ht : τ w with
    | top =>
      simpa only [gN,u,g,ht,WithTop.recTopCoe_top,Function.comp_def] using hw.comp htN
    | coe t =>
      have hu' : ∀ᶠ n : ℕ in atTop, t ≤ (n : ℝ≥0) := (htN.eventually (eventually_ge_atTop t))
      apply tendsto_const_nhds.congr' 
      filter_upwards [hu'] with n hn
      have huEq : u n w = t := by
        apply WithTop.coe_inj.mp
        rw [hUC n w, ht, min_eq_left (WithTop.coe_le_coe.mpr hn)]
      simp [gN,g,ht,huEq]
  exact Kyprianou.Ch09.nonnegativeLimitExpectationLeV1 P gN g _ (integral_nonneg (hz 0))
    (fun n => (hN n).1) (fun n => Eventually.of_forall (hNpos n)) (fun n => (hN n).2) hGlim
