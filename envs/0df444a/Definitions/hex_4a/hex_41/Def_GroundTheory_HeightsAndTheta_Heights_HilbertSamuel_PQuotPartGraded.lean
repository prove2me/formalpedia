-- Prove2me | Definitions.hex_4a.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PQuotPartGraded
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PQuotPartGraded
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T13:18:51.91622+00:00
-- url     : https://prove2.me/theorems/4a41e53f-8ea4-5ddc-b45c-92d02fb071cd
-- title:
--   PQuot Part Graded
-- statement:
--   Definitions and structural lemmas for PQuot Part Graded, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PQuotPartGraded.lean

import Mathlib
import Definitions.hex_67.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsQuotPartGraded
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
namespace QuotPartGraded
variable {S : Type} [CommRing S] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
open Classical in

def blockWeight (ι : K → Type) : (Σ k, ι k) → (K → ℤ) := fun x => Pi.single x.1 1
attribute [local instance] MvPolynomial.weightedGradedAlgebra
end QuotPartGraded
attribute [local instance] MvPolynomial.weightedGradedAlgebra
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


