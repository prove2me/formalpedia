-- Prove2me | Definitions.hex_8d.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsSegreDivisor
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsSegreDivisor
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T10:45:25.122772+00:00
-- url     : https://prove2.me/theorems/8d522c4d-71b5-52dd-8e12-da9b30f9055a
-- title:
--   Statements Segre Divisor
-- statement:
--   Definitions and structural lemmas for Statements Segre Divisor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/StatementsSegreDivisor.lean

import Mathlib
import Definitions.hex_69.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_IsFieldIntersection
import Definitions.hex_1f.hex_91.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_Inhabit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1
universe u v w
def SegreDivisor.Statement : Prop :=
  ∀ (K : Type u) [Fintype K] (ι : K → Type v) [∀ k, Fintype (ι k)] (F : Type w) [Field F]
    (V : Ideal (MRingOver F ι)) (n : ℕ), IsProjVarF V (n + 1) →
    ∃ f : MRingOver F ι, IsMultiHomog f (fun _ => 1) ∧ f ∉ V ∧ divCycle V f ≠ 0
end GroundTheory.Heights₂.Heights.Targets


