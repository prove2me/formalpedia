-- Prove2me | solution 1 for EfronSteinApp.compactlySupported_smooth_memLp2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:22:20.322042+00:00
-- url     : https://prove2.me/submissions/ac0ee13d-4142-4186-b0d9-7c5e9c6de055

import Definitions.hex_13.hex_cd.Def_SLT_GaussianPoincare_RademacherApprox
import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Normed.Group.Bounded
import Definitions.hex_99.hex_42.Def_SLT_GaussianPoincare_EfronSteinApp
import Theorems.hex_9d.hex_4f.Thm_EfronSteinApp_CompactlySupportedSmooth_continuous
import Theorems.hex_95.hex_99.Thm_EfronSteinApp_compactlySupported_smooth_integrable_sq

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal Topology
open EfronSteinApp
variable {Ω : Type*}
variable [MeasurableSpace Ω]
namespace EfronSteinApp
theorem _root_.solution {f : ℝ → ℝ}
    (hf : CompactlySupportedSmooth f)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEStronglyMeasurable X P) :
    MemLp (fun ω => f (X ω)) 2 P := by
  have haesm : AEStronglyMeasurable (fun ω => f (X ω)) P :=
    hf.continuous.aestronglyMeasurable.comp_aemeasurable hX.aemeasurable
  rw [memLp_two_iff_integrable_sq haesm]
  exact compactlySupported_smooth_integrable_sq hf hX
end EfronSteinApp
