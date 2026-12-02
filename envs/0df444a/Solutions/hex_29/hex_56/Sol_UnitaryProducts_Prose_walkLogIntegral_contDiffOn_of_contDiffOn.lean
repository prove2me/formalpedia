-- Prove2me | solution 1 for UnitaryProducts.Prose.walkLogIntegral_contDiffOn_of_contDiffOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:41:37.39789+00:00
-- url     : https://prove2.me/submissions/7a9b9cd8-0833-45d6-a7cf-d922e1cd5be5

module
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Topology.MetricSpace.Thickening
public import Definitions.hex_09.hex_97.Def_UnitaryProducts_Prose_WalkLogLocal
public import Theorems.hex_e6.hex_73.Thm_UnitaryProducts_Prose_walkLogIntegral_contDiffOn_two
public import Theorems.hex_dd.hex_2f.Thm_UnitaryProducts_contDiffOn_walkLogIntegrand
public import Theorems.hex_a3.hex_99.Thm_UnitaryProducts_contDiffOn_walkLogResolvent


set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory UnitaryProducts.Corrector
open scoped Topology Matrix.Norms.L2Operator Pointwise
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution {V : ℝ → 𝕄} {a b : ℝ}
    (hab : a < b) (hc : ContDiffOn ℝ 2 V (Icc a b))
    (hu : ∀ s ∈ Icc a b, ∀ u ∈ Icc (0 : ℝ) 1, IsUnit (1 + u • (V s - 1))) :
    let D := derivWithin V (Icc a b)
    let E := derivWithin D (Icc a b)
    ContDiffOn ℝ 2 (fun s ↦ walkLogIntegral (V s)) (Icc a b) ∧
      ContinuousOn (fun s ↦ walkLogSecondIntegral (V s) (D s) (E s)) (Icc a b) ∧
      (∀ s ∈ Icc a b, HasDerivWithinAt (fun t ↦ walkLogIntegral (V t))
        (walkLogFirstIntegral (V s) (D s)) (Icc a b) s) ∧
      (∀ s ∈ Icc a b, HasDerivWithinAt (fun t ↦ walkLogFirstIntegral (V t) (D t))
        (walkLogSecondIntegral (V s) (D s) (E s)) (Icc a b) s) := by
  intro D E
  have huniq := uniqueDiffOn_Icc hab
  have hD : ContDiffOn ℝ 1 D (Icc a b) := hc.derivWithin huniq (by norm_num)
  have hE : ContinuousOn E (Icc a b) := hD.continuousOn_derivWithin huniq (by norm_num)
  have hZ := (contDiffOn_walkLogResolvent hc hu).continuousOn
  have hFint := (contDiffOn_walkLogIntegrand hc hu).continuousOn
  apply walkLogIntegral_contDiffOn_two hab hc.continuousOn hD.continuousOn hE _ _ hu hZ hFint
  · intro s hs
    exact ((hc.differentiableOn (by norm_num) s ⟨hs.1.le, hs.2.le⟩).hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)
  · intro s hs
    exact ((hD.differentiableOn (by norm_num) s ⟨hs.1.le, hs.2.le⟩).hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)
end UnitaryProducts.Prose
