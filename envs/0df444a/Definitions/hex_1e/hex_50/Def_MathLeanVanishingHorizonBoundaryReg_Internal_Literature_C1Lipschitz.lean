-- Prove2me | Definitions.hex_1e.hex_50.Def_MathLeanVanishingHorizonBoundaryReg_Internal_Literature_C1Lipschitz
-- name    : MathLeanVanishingHorizonBoundaryReg_Internal_Literature_C1Lipschitz
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T16:19:08.006049+00:00
-- url     : https://prove2.me/theorems/1e5030ea-a13e-53de-a2b6-99428717c68b
-- title:
--   C1 Lipschitz
-- statement:
--   Definitions and structural lemmas for C1 Lipschitz, from Philipp Svinger (philipp-svinger/Math_Lean_Palomar_Vanishing-Horizon-Boundary-Reg; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Boundary regularity for nonlocal operators with vanishing horizon development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/philipp-svinger/Math_Lean_Palomar_Vanishing-Horizon-Boundary-Reg/blob/b90e5cc8ac0d36dfedd84cbfe517acc58cbc1a4a/MathLeanVanishingHorizonBoundaryReg/Internal/Literature/C1Lipschitz.lean

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Prod
set_option autoImplicit true
open Filter Set Topology
open scoped ContDiff
namespace MathLeanVanishingHorizonBoundaryReg.Internal
section
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
def LipschitzNear (f : E → F) (x : E) : Prop :=
  ∃ K, ∃ S ∈ 𝓝 x, LipschitzOnWith K f S
variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
structure C1LipschitzAt (f : E → F) (x : E) : Prop where
  contDiffAt : ContDiffAt ℝ 1 f x
  derivative : LipschitzNear (fderiv ℝ f) x
end
end MathLeanVanishingHorizonBoundaryReg.Internal


