-- Prove2me | solution 1 for MathLeanVanishingHorizonBoundaryReg.Internal.normalCoordinates_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T16:21:33.170481+00:00
-- url     : https://prove2.me/submissions/c19538bd-59bb-4a8e-8a1d-fd4dcb22dbf7

import Definitions.hex_59.hex_f9.Def_MathLeanVanishingHorizonBoundaryReg_Interface_Definitions
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring
import Definitions.hex_d0.hex_9d.Def_MathLeanVanishingHorizonBoundaryReg_Internal_Foundation_DomainGeometry

set_option autoImplicit true
open Metric MeasureTheory Set Topology
open scoped InnerProductSpace
open MathLeanVanishingHorizonBoundaryReg MathLeanVanishingHorizonBoundaryReg.Internal
namespace MathLeanVanishingHorizonBoundaryReg.Internal
theorem _root_.solution {d : ℕ} (n : Ambient d) (hn : ‖n‖ = 1)
    (p : (ℝ ∙ n).orthogonal) (t : ℝ) :
    normalCoordinates n hn (p, t) = (p : Ambient d) + t • n := by
  simp [normalCoordinates, normalCoordinatesL2, lineLinearIsometryEquiv,
    Submodule.orthogonalDecomposition_symm_apply, add_comm]
end MathLeanVanishingHorizonBoundaryReg.Internal
