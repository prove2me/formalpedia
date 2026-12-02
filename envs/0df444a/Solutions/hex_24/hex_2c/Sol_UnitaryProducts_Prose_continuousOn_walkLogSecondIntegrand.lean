-- Prove2me | solution 1 for UnitaryProducts.Prose.continuousOn_walkLogSecondIntegrand
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:38:46.681644+00:00
-- url     : https://prove2.me/submissions/7379487b-d5ea-4d2d-a1a9-fa8ed2e9cfbf

module
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Topology.MetricSpace.Thickening
public import Definitions.hex_09.hex_97.Def_UnitaryProducts_Prose_WalkLogLocal
public import Theorems.hex_80.hex_1a.Thm_UnitaryProducts_continuousOn_walkLogResolvent


set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory UnitaryProducts.Corrector
open scoped Topology Matrix.Norms.L2Operator Pointwise
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
namespace UnitaryProducts.Prose
theorem _root_.solution {V D E : ℝ → A} {S : Set ℝ}
    (hV : ContinuousOn V S) (hD : ContinuousOn D S) (hE : ContinuousOn E S)
    (hu : ∀ s ∈ S, ∀ u ∈ Icc (0 : ℝ) 1, IsUnit (1 + u • (V s - 1))) :
    ContinuousOn (fun p : ℝ × ℝ ↦
      walkLogResolvent (V p.1) p.2 * E p.1 * walkLogResolvent (V p.1) p.2 -
        (2 * p.2) • (walkLogResolvent (V p.1) p.2 * D p.1 *
          walkLogResolvent (V p.1) p.2 * D p.1 * walkLogResolvent (V p.1) p.2))
      (S ×ˢ Icc (0 : ℝ) 1) := by
  have hZ := continuousOn_walkLogResolvent hV hu
  have hD' : ContinuousOn (fun p : ℝ × ℝ ↦ D p.1) (S ×ˢ Icc (0 : ℝ) 1) :=
    hD.comp continuous_fst.continuousOn (fun p hp ↦ hp.1)
  have hE' : ContinuousOn (fun p : ℝ × ℝ ↦ E p.1) (S ×ˢ Icc (0 : ℝ) 1) :=
    hE.comp continuous_fst.continuousOn (fun p hp ↦ hp.1)
  exact ((hZ.mul hE').mul hZ).sub
    ((continuousOn_const.mul continuous_snd.continuousOn).smul
      ((((hZ.mul hD').mul hZ).mul hD').mul hZ))
end UnitaryProducts.Prose
