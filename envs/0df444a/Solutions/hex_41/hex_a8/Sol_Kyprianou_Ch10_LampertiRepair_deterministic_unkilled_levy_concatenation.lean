-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.deterministic_unkilled_levy_concatenation
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-14T00:31:18.724103+00:00
-- url     : https://prove2.me/submissions/911936ac-2a02-402d-a68f-bcd1105eaa6c

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {D F : Type*} [MeasurableSpace D] [MeasurableSpace F]
    (P : Measure D) (Q : Measure F) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : ℝ≥0 → D → ℝ) (Z : ℝ≥0 → F → ℝ) (a : ℝ≥0)
    (hX : ∀ t, Measurable (X t)) (hZ : ∀ t, Measurable (Z t))
    (hI : IndepFun (fun w t => X (min t a) w)
      (fun w t => X (a+t) w - X a w) P)
    (hFuture : P.map (fun w t => X (a+t) w - X a w) = Q.map (fun w t => Z t w)) :
    (P.prod Q).map (fun p (t : ℝ≥0) =>
      if t < a then X t p.1 else X a p.1 + Z (t-a) p.2) = P.map (fun w t => X t w) := by
  have hU : Measurable (fun (w : D) (t : ℝ≥0) => X (min t a) w) :=
    measurable_pi_lambda _ (fun t => hX _)
  have hV : Measurable (fun (w : D) (t : ℝ≥0) => X (a+t) w - X a w) :=
    measurable_pi_lambda _ (fun t => (hX _).sub (hX _))
  have hZ' : Measurable (fun (w : F) (t : ℝ≥0) => Z t w) :=
    measurable_pi_lambda _ (fun t => hZ _)
  let G : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) → (ℝ≥0 → ℝ) :=
    fun p t => if t < a then p.1 t else p.1 a + p.2 (t - a)
  have hG : Measurable G := by
    refine measurable_pi_lambda _ (fun t => ?_)
    by_cases h : t < a
    · simp only [G, h, if_true]
      exact (measurable_pi_apply t).comp measurable_fst
    · simp only [G, h, if_false]
      exact ((measurable_pi_apply a).comp measurable_fst).add
        ((measurable_pi_apply (t - a)).comp measurable_snd)
  have h1 := (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable).1 hI
  rw [hFuture] at h1
  have h2 : (P.map (fun w t => X (min t a) w)).prod (Q.map (fun w t => Z t w))
      = (P.prod Q).map (Prod.map (fun w t => X (min t a) w) (fun w t => Z t w)) :=
    Measure.map_prod_map P Q hU hZ'
  have e1 : (fun (p : D × F) (t : ℝ≥0) =>
      if t < a then X t p.1 else X a p.1 + Z (t-a) p.2)
      = G ∘ (Prod.map (fun w t => X (min t a) w) (fun w t => Z t w)) := by
    funext p t
    by_cases h : t < a
    · simp [G, h, min_eq_left h.le]
    · simp [G, h]
  have e2 : (fun (w : D) (t : ℝ≥0) => X t w)
      = G ∘ (fun w => ((fun t => X (min t a) w), (fun t => X (a+t) w - X a w))) := by
    funext w t
    by_cases h : t < a
    · simp [G, h, min_eq_left h.le]
    · simp [G, h, add_tsub_cancel_of_le (not_lt.1 h)]
  rw [e1, e2, ← Measure.map_map hG (hU.prodMap hZ'), ← h2, ← h1,
    Measure.map_map hG (hU.prodMk hV)]
