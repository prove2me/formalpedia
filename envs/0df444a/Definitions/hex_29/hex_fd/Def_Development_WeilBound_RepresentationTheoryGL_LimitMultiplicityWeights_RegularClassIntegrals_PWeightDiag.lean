-- Prove2me | Definitions.hex_29.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_PWeightDiag
-- name    : Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_PWeightDiag
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T14:08:50.802708+00:00
-- url     : https://prove2.me/theorems/29fdd3f1-a5bd-519e-b485-12a99f723eb2
-- title:
--   PWeight Diag
-- statement:
--   Definitions and structural lemmas for PWeight Diag, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/PWeightDiag.lean

import Definitions.hex_a5.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_ClosedGraph
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary GlobalTheory.Orb Matrix
open scoped ContDiff ComplexConjugate Pointwise
noncomputable section
namespace MainStatements.WeightKernel.PWeightDiag
def N {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : ℝ := ∑ a, ∑ b, Complex.normSq (M a b)
def bump : ContDiffBump (1 : ℝ) := ⟨1/4, 1/2, by norm_num, by norm_num⟩
def θ : ℝ → ℝ := fun x => bump x
def Bw {n : ℕ} (l : Fin n → ℂ) (e : Fin n → MainStatements.WeightKernel.Mx n → MainStatements.WeightKernel.Mx n) : MainStatements.WeightKernel.Mx n × MainStatements.WeightKernel.Mx n → ℝ :=
  fun p => ∏ i ∈ Finset.univ.filter (fun i => 1 < ‖l i‖), θ (N (Matrix.of (e i p.1) * Matrix.of p.2))
end MainStatements.WeightKernel.PWeightDiag


