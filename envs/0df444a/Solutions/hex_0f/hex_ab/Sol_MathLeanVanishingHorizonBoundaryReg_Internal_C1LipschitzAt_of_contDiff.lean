-- Prove2me | solution 1 for MathLeanVanishingHorizonBoundaryReg.Internal.C1LipschitzAt.of_contDiff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T16:19:36.087354+00:00
-- url     : https://prove2.me/submissions/0552cb10-187b-405d-b4e2-d537079e1094

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Prod
import Definitions.hex_1e.hex_50.Def_MathLeanVanishingHorizonBoundaryReg_Internal_Literature_C1Lipschitz

set_option autoImplicit true
open Filter Set Topology
open scoped ContDiff
open MathLeanVanishingHorizonBoundaryReg MathLeanVanishingHorizonBoundaryReg.Internal
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
namespace MathLeanVanishingHorizonBoundaryReg.Internal
namespace C1LipschitzAt
theorem _root_.solution {f : E → F} {x : E} (hf : ContDiff ℝ ∞ f) :
    C1LipschitzAt f x := by
  have hf2 : ContDiffAt ℝ 2 f x := hf.contDiffAt.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  exact ⟨hf2.of_le (by norm_num), (hf2.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith⟩
end C1LipschitzAt
end MathLeanVanishingHorizonBoundaryReg.Internal
