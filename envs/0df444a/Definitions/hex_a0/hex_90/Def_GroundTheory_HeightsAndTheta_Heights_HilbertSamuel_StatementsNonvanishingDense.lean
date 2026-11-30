-- Prove2me | Definitions.hex_a0.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNonvanishingDense
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNonvanishingDense
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T12:49:23.61286+00:00
-- url     : https://prove2.me/theorems/a090a508-be22-5382-8f50-10c2c6810e04
-- title:
--   Statements Nonvanishing Dense
-- statement:
--   Definitions and structural lemmas for Statements Nonvanishing Dense, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsNonvanishingDense.lean

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory
def NonvanishingDense.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P : Ideal (MRing ι)) (d : ℕ)
    (f : MRing ι), IsArithVar P d → f ∉ P →
    mcPts P ⊆ closure {z | z ∈ mcPts P ∧ eval z (map (Int.castRingHom ℂ) f) ≠ 0}
end GroundTheory.Heights₂.Heights.HilbertSamuel


