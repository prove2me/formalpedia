-- Prove2me | solution 1 for MathLeanVanishingHorizonBoundaryReg.Internal.exists_boundaryTangentNormal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T16:21:32.635602+00:00
-- url     : https://prove2.me/submissions/ce5c81f0-9a6c-4e5b-8a52-d5baecc20cb7

import Definitions.hex_59.hex_f9.Def_MathLeanVanishingHorizonBoundaryReg_Interface_Definitions
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring
import Definitions.hex_d0.hex_9d.Def_MathLeanVanishingHorizonBoundaryReg_Internal_Foundation_DomainGeometry
import Theorems.hex_21.hex_1d.Thm_MathLeanVanishingHorizonBoundaryReg_Internal_exists_tangent_normal

set_option autoImplicit true
open Metric MeasureTheory Set Topology
open scoped InnerProductSpace
open MathLeanVanishingHorizonBoundaryReg MathLeanVanishingHorizonBoundaryReg.Internal
namespace MathLeanVanishingHorizonBoundaryReg.Internal
theorem _root_.solution {d : ℕ} {params : OperatorParameters d}
    (problem : BoundaryProblem params) {z : Ambient d} (hz : z ∈ frontier problem.domain) :
    ∃ n, IsBoundaryTangentNormal problem z n := by
  obtain ⟨n, hn, hIn, hOut⟩ := exists_tangent_normal problem hz
  exact ⟨n, hz, hn, hIn, hOut⟩
end MathLeanVanishingHorizonBoundaryReg.Internal
