-- Prove2me | Definitions.hex_ea.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceLevelSet
-- name    : GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceLevelSet
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:18:47.052647+00:00
-- url     : https://prove2.me/theorems/ea0e7874-ef70-5bd3-99ab-f22087964a27
-- title:
--   PSlice Level Set
-- statement:
--   Definitions and structural lemmas for PSlice Level Set, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceLevelSet.lean

import Mathlib
import Definitions.hex_cc.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceLevelSet
import Definitions.hex_f6.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceLevelSetSmooth
import Definitions.hex_91.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffDominated
import Definitions.hex_70.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_LogIntegrableOnOfLogIntegrable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets ReciprocityTheory.AnForm.A
open scoped ContDiff
noncomputable section
namespace SliceLevelSet
def moll (k : ℕ) : ContDiffBump (0 : ℝ) :=
  ⟨((k : ℝ) + 1)⁻¹ / 2, ((k : ℝ) + 1)⁻¹, by positivity, by
    have : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    linarith⟩
def smooth (a : ℝ → ℝ) (k : ℕ) : ℝ → ℝ :=
  convolution ((moll k).normed volume) a (ContinuousLinearMap.lsmul ℝ ℝ) volume
end SliceLevelSet
end
end GroundTheory.Heights₂.Heights


