-- Prove2me | Definitions.hex_67.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsQuotPartGraded
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsQuotPartGraded
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T13:10:49.17483+00:00
-- url     : https://prove2.me/theorems/677b3fd8-8611-5127-a8c6-886b50237f29
-- title:
--   Statements Quot Part Graded
-- statement:
--   Definitions and structural lemmas for Statements Quot Part Graded, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsQuotPartGraded.lean

import Mathlib
import Definitions.hex_e9.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAmpleOfGenTwist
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
def QuotPartGraded.Statement : Prop :=
  ∀ (S : Type) [CommRing S] (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)]
    (V : Ideal (MRingOver S ι)), IsMultiHomogIdeal V → KH.IsMGraded S ι (KH.quotPart S V)
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


