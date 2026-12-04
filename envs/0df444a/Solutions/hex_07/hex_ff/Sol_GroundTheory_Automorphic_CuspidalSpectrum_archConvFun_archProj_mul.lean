-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.archConvFun_archProj_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:33:50.717468+00:00
-- url     : https://prove2.me/submissions/6f1ab3b5-320a-4f3c-993e-aaa424465e96

import Mathlib
import Definitions.hex_9e.hex_70.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsLintegralConstantTermL2SqLe
import Definitions.hex_67.hex_1e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Smoothing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (ν : Measure (ArchUnits K n)) [ν.IsHaarMeasure]
variable {β : ArchMatrix K n → ℝ}
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution (C : ArchUnits K n) (g : normOneGL K n → ℂ) (w : normOneGL K n) :
    archConvFun ν β g (archProj K n C * w) =
      ∫ A, (β ((C * A : ArchUnits K n) : ArchMatrix K n) : ℂ) *
        g ((archProj K n A)⁻¹ * w) ∂ν := by
  rw [archConvFun, ← integral_mul_left_eq_self _ C]
  refine integral_congr_ae (Eventually.of_forall fun A => ?_)
  change (β ((C * A : ArchUnits K n) : ArchMatrix K n) : ℂ) *
    g ((archProj K n (C * A))⁻¹ * (archProj K n C * w)) = _
  rw [map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
end GroundTheory.Automorphic.CuspidalSpectrum
