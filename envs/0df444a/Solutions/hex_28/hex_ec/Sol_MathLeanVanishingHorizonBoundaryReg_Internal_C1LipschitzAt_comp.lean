-- Prove2me | solution 1 for MathLeanVanishingHorizonBoundaryReg.Internal.C1LipschitzAt.comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T16:21:58.237294+00:00
-- url     : https://prove2.me/submissions/c29b9a12-4d28-4cf0-a2c9-a34986d2ca65

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Prod
import Definitions.hex_1e.hex_50.Def_MathLeanVanishingHorizonBoundaryReg_Internal_Literature_C1Lipschitz
import Theorems.hex_cb.hex_16.Thm_MathLeanVanishingHorizonBoundaryReg_Internal_LipschitzNear_congr
import Theorems.hex_61.hex_85.Thm_MathLeanVanishingHorizonBoundaryReg_Internal_LipschitzNear_prod
import Theorems.hex_79.hex_b9.Thm_MathLeanVanishingHorizonBoundaryReg_Internal_LipschitzNear_comp
import Theorems.hex_ba.hex_9c.Thm_MathLeanVanishingHorizonBoundaryReg_Internal_C1LipschitzAt_congr
import Theorems.hex_c9.hex_d7.Thm_MathLeanVanishingHorizonBoundaryReg_Internal_C1LipschitzAt_prod

set_option autoImplicit true
open Filter Set Topology
open scoped ContDiff
open MathLeanVanishingHorizonBoundaryReg MathLeanVanishingHorizonBoundaryReg.Internal
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
namespace MathLeanVanishingHorizonBoundaryReg.Internal
namespace C1LipschitzAt
theorem _root_.solution {f : E → F} {g : F → G} {x : E}
    (hg : C1LipschitzAt g (f x)) (hf : C1LipschitzAt f x) : C1LipschitzAt (g ∘ f) x := by
  refine ⟨hg.contDiffAt.comp x hf.contDiffAt, ?_⟩
  let A : (F →L[ℝ] G) × (E →L[ℝ] F) → (E →L[ℝ] G) := fun q ↦ q.1.comp q.2
  have hA : ContDiff ℝ ∞ A := contDiff_fst.clm_comp contDiff_snd
  have h := (hA.contDiffAt.of_le (by simp) :
    ContDiffAt ℝ 1 A (fderiv ℝ g (f x), fderiv ℝ f x)).exists_lipschitzOnWith
  have hgf : LipschitzNear (fderiv ℝ g ∘ f) x :=
    hg.derivative.comp (f := f) (x := x) hf.contDiffAt.exists_lipschitzOnWith
      hf.contDiffAt.continuousAt
  have hcomp := LipschitzNear.comp
    (f := fun y ↦ (fderiv ℝ g (f y), fderiv ℝ f y)) (x := x) h
    (hgf.prod hf.derivative)
    (((hg.contDiffAt.continuousAt_fderiv (by simp)).comp hf.contDiffAt.continuousAt).prodMk
      (hf.contDiffAt.continuousAt_fderiv (by simp)))
  apply hcomp.congr
  filter_upwards [hf.contDiffAt.eventually (by simp),
    hf.contDiffAt.continuousAt (hg.contDiffAt.eventually (by simp))] with y hy hy'
  change ContDiffAt ℝ 1 g (f y) at hy'
  exact ((hy'.differentiableAt (by simp)).hasFDerivAt.comp y
    (hy.differentiableAt (by simp)).hasFDerivAt).fderiv.symm
end C1LipschitzAt
end MathLeanVanishingHorizonBoundaryReg.Internal
