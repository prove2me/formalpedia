-- Prove2me | Definitions.hex_20.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedProductNonneg
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedProductNonneg
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T13:11:00.08223+00:00
-- url     : https://prove2.me/theorems/202549d0-8d4f-5470-8d5c-dff1aefdeeb4
-- title:
--   Statements Generated Product Nonneg
-- statement:
--   Definitions and structural lemmas for Statements Generated Product Nonneg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsGeneratedProductNonneg.lean

import Mathlib
import Definitions.hex_f9.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AmpleSt
import Definitions.hex_1f.hex_91.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_Inhabit
import Definitions.hex_e9.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAmpleOfGenTwist
import Definitions.hex_0a.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyBridgeFull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
def GeneratedProductNonneg.Statement : Prop :=
  ∀ (F : Type) [Field F] (K : Type) [Fintype K] [LinearOrder K] (ι : K → Type)
    [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)] (I : IFamily F ι) (V : Ideal (MRingOver F ι)) (m : ℕ)
    (β : Fin m → K → ℤ),
    IsFieldIntersection I → IsProjVarF V m → (∀ j, KH.GeneratedV F V (β j)) → 0 ≤ I V m β
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


