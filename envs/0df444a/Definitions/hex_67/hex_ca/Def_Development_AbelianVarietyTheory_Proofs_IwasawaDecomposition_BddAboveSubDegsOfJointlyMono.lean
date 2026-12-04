-- Prove2me | Definitions.hex_67.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BddAboveSubDegsOfJointlyMono
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BddAboveSubDegsOfJointlyMono
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T10:50:16.07908+00:00
-- url     : https://prove2.me/theorems/67cac151-f041-523a-a9fb-04d67d99319b
-- title:
--   Bdd Above Sub Degs Of Jointly Mono
-- statement:
--   Definitions and structural lemmas for Bdd Above Sub Degs Of Jointly Mono, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BddAboveSubDegsOfJointlyMono.lean

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallySubsingletonCohTwistZOfIsProjOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh (IsFiniteQC)
namespace GlobalTheory.VB
variable {k : Type} [Field k] {C : Scheme.{0}} [Algebra k Γ(C, ⊤)] [IsIntegral C]
end GlobalTheory.VB


