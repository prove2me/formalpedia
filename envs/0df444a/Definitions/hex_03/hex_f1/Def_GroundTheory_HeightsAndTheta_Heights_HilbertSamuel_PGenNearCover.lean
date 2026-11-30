-- Prove2me | Definitions.hex_03.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenNearCover
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenNearCover
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:45:10.45118+00:00
-- url     : https://prove2.me/theorems/03f11f7d-033b-5e1e-9344-d8cdec3186a2
-- title:
--   PGen Near Cover
-- statement:
--   Definitions and structural lemmas for PGen Near Cover, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenNearCover.lean

import Mathlib
import Definitions.hex_06.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenNearCover
import Definitions.hex_6a.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGradedSubmodules
import Definitions.hex_f6.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CycDim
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
namespace GenNearCover
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {S : Type*} [CommRing S] {K : Type*} [Fintype K] [DecidableEq K] {ι : K → Type*}
  [∀ k, Fintype (ι k)]
def blockDeg (p : Σ k, ι k) : K → ℕ := Pi.single p.1 1
omit [DecidableEq K] [∀ k, Fintype (ι k)] in

def cellProd (S : Type*) [CommRing S] (I : ∀ k, Finset (ι k)) : MRingOver S ι :=
  ∏ k, ∏ i ∈ I k, X ⟨k, i⟩
end GenNearCover
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


