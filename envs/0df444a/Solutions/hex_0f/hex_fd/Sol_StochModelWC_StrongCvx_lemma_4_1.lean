-- Prove2me | solution 1 for StochModelWC.StrongCvx.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:53:44.46936+00:00
-- url     : https://prove2.me/submissions/23eb0a76-c1ad-461f-893f-16fd61a0195c

import Theorems.hex_ed.hex_8a.Thm_StochModelWC_Convex_lemma_4_1
import Mathlib
import Definitions.hex_32.hex_63.Def_StochModelWC_ModelBased_Basic
import Definitions.hex_36.hex_05.Def_StochModelWC_ModelBased_AssumptionB

open MeasureTheory Filter Topology
namespace StochModelWC.StrongCvx

/-- Lemma 4.1 (p. 18): under Assumption B, `φ = f + r` is `(τ + η)`-weakly convex (on `dom r = D`) and `f` is
`L`-Lipschitz on `U`. -/
theorem _root_.solution {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U D : Set (EuclideanSpace ℝ (Fin d))) (f r : EuclideanSpace ℝ (Fin d) → ℝ)
    (model : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Ω → ℝ)
    (τ η L : ℝ) (Lfun : Ω → ℝ)
    (hD : D.Nonempty) (hf : LocallyLipschitz f)
    (hB : StochModelWC.ModelBased.AssumptionB P U D f r model τ η L Lfun) :
    StochModelWC.ModelBased.IsWeaklyConvexOn D (τ + η) (fun y => f y + r y) ∧
      ∀ x ∈ U, ∀ y ∈ U, |f x - f y| ≤ L * ‖x - y‖ := by
  exact (_root_.StochModelWC.Convex.lemma_4_1 P U D f r model τ η L Lfun hD hf hB)

end StochModelWC.StrongCvx

