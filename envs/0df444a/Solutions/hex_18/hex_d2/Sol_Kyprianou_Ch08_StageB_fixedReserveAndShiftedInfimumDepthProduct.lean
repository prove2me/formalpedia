-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.fixedReserveAndShiftedInfimumDepthProduct
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:06:12.553427+00:00
-- url     : https://prove2.me/submissions/f8882317-583f-492c-a0d8-3075252622e0

import Theorems.hex_01.hex_ad.Thm_Kyprianou_Ch08_StageB_fixedReserveAndFutureIncrementPathProduct
import Theorems.hex_97.hex_0a.Thm_Kyprianou_Ch08_StageB_rawPathInclusiveDepthObservable
import Theorems.hex_3b.hex_ff.Thm_AvramDividend_Classical_levy_path_bddBelow_finite_horizon
import Mathlib.MeasureTheory.Measure.Prod

open Filter MeasureTheory ProbabilityTheory Set AvramDividend.Classical
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false

/-- An independent horizon can be adjoined to the full future path:
    the current reserve and the future depth are independent, with
    the depth distributed as the original-path depth at that horizon. -/
theorem solution {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} (X : SpectrallyNegativeLevy P F) (s : ℝ≥0)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    let A : Ω × ℝ → ℝ := fun p => -sInf {y : ℝ | ∃ t : ℝ≥0,
      t ≤ p.2.toNNReal ∧ y = X.X t p.1}
    let B : Ω × ℝ → ℝ := fun p => -sInf {y : ℝ | ∃ t : ℝ≥0,
      t ≤ p.2.toNNReal ∧ y = X.X (s+t) p.1 - X.X s p.1}
    Measurable A ∧ Measurable B ∧
      Measure.map (fun p : Ω × ℝ => (X.X s p.1, B p)) (P.prod μ) =
        (P.map (X.X s)).prod ((P.prod μ).map A) := by
  classical
  intro A B
  haveI := X.isProbability
  obtain ⟨G, hG, hGeom⟩ := Kyprianou.Ch08.StageB.rawPathInclusiveDepthObservable
  let U : Ω → ℝ := X.X s
  let Y : Ω → (ℝ≥0 → ℝ) := fun w t => X.X t w
  let Z : Ω → (ℝ≥0 → ℝ) := fun w t => X.X (s+t) w - X.X s w
  have hXm (t : ℝ≥0) : Measurable (X.X t) := (X.adapted t).mono (F.le t) le_rfl
  have hU : Measurable U := hXm s
  have hY : Measurable Y := measurable_pi_lambda _ hXm
  have hZ : Measurable Z := measurable_pi_lambda _ fun t => (hXm (s+t)).sub (hXm s)
  have hAB (w : Ω) (T : ℝ≥0) :
      BddBelow {y : ℝ | ∃ t : ℝ≥0, t ≤ T ∧ y = Z w t} := by
    obtain ⟨a, ha⟩ := levy_path_bddBelow_finite_horizon X (s+T) w
    refine ⟨a - X.X s w, ?_⟩
    rintro y ⟨t, ht, rfl⟩
    exact sub_le_sub_right (ha (show X.X (s+t) w ∈
      {y : ℝ | ∃ t : ℝ≥0, t ≤ s+T ∧ y = X.X t w} from
        ⟨s+t, add_le_add_right ht s, rfl⟩)) _
  have hRight (w : Ω) (t : ℝ≥0) : ContinuousWithinAt (Z w) (Ici t) t := by
    refine ((X.rightCont w (s+t)).comp
      (continuous_const.add continuous_id).continuousWithinAt ?_).sub continuousWithinAt_const
    intro a ha
    exact (show s+t ≤ s+a from add_le_add_right (show t ≤ a from ha) s)
  have hA : A = G ∘ Prod.map Y id := by
    funext p
    exact (hGeom (Y p.1) (X.X_zero p.1) (X.rightCont p.1)
      (fun T => levy_path_bddBelow_finite_horizon X T p.1) p.2).symm
  have hB : B = G ∘ Prod.map Z id := by
    funext p
    exact (hGeom (Z p.1) (by simp [Z]) (hRight p.1) (hAB p.1) p.2).symm
  have hLaw : P.map (fun w => (U w,Z w)) = (P.map U).prod (P.map Y) :=
    Kyprianou.Ch08.StageB.fixedReserveAndFutureIncrementPathProduct X s
  haveI : IsProbabilityMeasure (P.map U) := Measure.isProbabilityMeasure_map hU.aemeasurable
  haveI : IsProbabilityMeasure (P.map Y) := Measure.isProbabilityMeasure_map hY.aemeasurable
  have hAssoc : Measurable (MeasurableEquiv.prodAssoc :
      (ℝ × (ℝ≥0 → ℝ)) × ℝ ≃ᵐ ℝ × ((ℝ≥0 → ℝ) × ℝ)) :=
    MeasurableEquiv.prodAssoc.measurable
  have hf : Measurable fun w => (U w, Z w) := hU.prodMk hZ
  refine ⟨hA ▸ hG.comp (hY.prodMap measurable_id),
    hB ▸ hG.comp (hZ.prodMap measurable_id), ?_⟩
  rw [hA, hB, ← Measure.map_map hG (hY.prodMap measurable_id),
    ← Measure.map_prod_map P μ hY measurable_id, Measure.map_id]
  have hProduct := Measure.map_prod_map (P.map U) ((P.map Y).prod μ) measurable_id hG
  rw [Measure.map_id] at hProduct
  rw [hProduct]
  have heq : (fun p : Ω × ℝ => (X.X s p.1, (G ∘ Prod.map Z id) p)) =
      Prod.map id G ∘ MeasurableEquiv.prodAssoc ∘ Prod.map (fun w => (U w,Z w)) id := rfl
  rw [heq, ← Measure.map_map (measurable_id.prodMap hG)
      (hAssoc.comp (hf.prodMap measurable_id)),
    ← Measure.map_map hAssoc (hf.prodMap measurable_id),
    ← Measure.map_prod_map P μ hf measurable_id, Measure.map_id,
    hLaw, Measure.prodAssoc_prod]
