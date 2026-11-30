-- Prove2me | Definitions.hex_dc.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsSegreComponent
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsSegreComponent
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T10:45:26.550691+00:00
-- url     : https://prove2.me/theorems/dc796d86-6ce3-5ec1-8859-27d100641e7a
-- title:
--   Statements Segre Component
-- statement:
--   Definitions and structural lemmas for Statements Segre Component, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/StatementsSegreComponent.lean

import Mathlib
import Definitions.hex_69.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_IsFieldIntersection
import Definitions.hex_1f.hex_91.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_Inhabit
import Definitions.hex_56.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsMonomialNotMem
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
def SegreComponent.Statement : Prop :=
  ∀ (K : Type u) [Fintype K] (ι : K → Type v) [∀ k, Fintype (ι k)] (F : Type w) [Field F]
    (V : Ideal (MRingOver F ι)) (n : ℕ) (f : MRingOver F ι), IsProjVarF V (n + 1) →
    IsMultiHomog f (fun _ => 1) → (divSupp V f).Nonempty
end GroundTheory.Heights₂.Heights.Targets


