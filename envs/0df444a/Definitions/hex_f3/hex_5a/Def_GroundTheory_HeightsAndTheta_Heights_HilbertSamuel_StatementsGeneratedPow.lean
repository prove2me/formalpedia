-- Prove2me | Definitions.hex_f3.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedPow
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedPow
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T14:42:12.987048+00:00
-- url     : https://prove2.me/theorems/f35a0355-273f-5952-994b-8eb46360d0ba
-- title:
--   Statements Generated Pow
-- statement:
--   Definitions and structural lemmas for Statements Generated Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsGeneratedPow.lean

import Mathlib
import Definitions.hex_ed.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftModel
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
def GeneratedPow.Statement : Prop :=
  ∀ (S : Type) [CommRing S] (K : Type) [Fintype K] [LinearOrder K] (ι : K → Type) [∀ k, Fintype (ι k)]
    [∀ k, LinearOrder (ι k)] (V : Ideal (MRingOver S ι)) (n : K → ℤ) (t : ℕ),
    KH.GeneratedV S V n → KH.GeneratedV S V (t • n)
end GroundTheory.Heights₂.Heights.HilbertSamuel


