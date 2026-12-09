-- Prove2me | solution 1 for Noba2021.Bridges.levyIncrementLawGridMean
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:42:14.444349+00:00
-- url     : https://prove2.me/submissions/8b64cb22-15f7-48d6-8b57-998580d6c39b

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_88.hex_90.Thm_Noba2021_Bridges_levyLevelIntegrable
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hM : Base M) :
    (∀ s d : ℝ≥0, P.map (fun ω => M.X (s+d) ω-M.X s ω) = P.map (M.X d)) ∧
    ∀ d : ℝ≥0, ∀ n : ℕ, (∫ ω, M.X ((n:ℝ≥0)*d) ω ∂P) =
      (n:ℝ)*(∫ ω, M.X d ω ∂P) := by
  have he (s d : ℝ≥0) : P.map (fun ω => M.X (s+d) ω-M.X s ω) = P.map (M.X d) := by
    have H := (M.levy.stationary_increments s d).map_eq
    change P.map (fun ω => M.X (s+d) ω-M.X s ω) = P.map (fun ω => M.X d ω-M.X 0 ω) at H
    rw [M.levy.start_zero] at H
    simpa only [sub_zero] using H
  refine ⟨he,?_⟩
  have hi (t : ℝ≥0) := Noba2021.Bridges.levyLevelIntegrable M hM t
  have hm (t : ℝ≥0) : Measurable (M.X t) := (M.adapted t).mono (F.le t) le_rfl
  have hadd (s t : ℝ≥0) : (∫ ω, M.X (s+t) ω ∂P) = (∫ ω, M.X s ω ∂P)+(∫ ω, M.X t ω ∂P) := by
    have hu := congrArg (fun μ : Measure ℝ => ∫ z, z ∂μ) (he s t)
    have hiM : Measurable (fun ω => M.X (s+t) ω-M.X s ω) := (hm (s+t)).sub (hm s)
    rw [integral_map hiM.aemeasurable (f := fun z : ℝ => z) measurable_id.aestronglyMeasurable,
      integral_map (hm t).aemeasurable (f := fun z : ℝ => z) measurable_id.aestronglyMeasurable] at hu
    change (∫ ω, M.X (s+t) ω-M.X s ω ∂P) = (∫ ω, M.X t ω ∂P) at hu
    rw [integral_sub (f := M.X (s+t)) (g := M.X s) (hi _) (hi _)] at hu
    linarith
  intro d n
  induction n with
  | zero => simp [M.levy.start_zero]
  | succ n ih =>
    simp only [Nat.cast_succ,add_mul,one_mul,hadd,ih]
