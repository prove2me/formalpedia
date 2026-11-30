-- Prove2me | Definitions.hex_68.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedMixedNonneg
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedMixedNonneg
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T13:02:45.992141+00:00
-- url     : https://prove2.me/theorems/686f464f-6960-48bd-8fa1-4a8d30e657f0
-- title:
--   Statements Generated Mixed Nonneg
-- statement:
--   Definitions and structural lemmas for Statements Generated Mixed Nonneg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsGeneratedMixedNonneg.lean

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_95.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHilbert
import Definitions.hex_02.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPerturb
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1
noncomputable section
def GeneratedMixedNonneg.Statement : Prop :=
  ∀ (F : Type) [Field F] (K : Type) [Fintype K] [LinearOrder K] (ι : K → Type) [∀ k, Fintype (ι k)]
    [∀ k, LinearOrder (ι k)] (V : Ideal (MRingOver F ι)) (n : ℕ) (bs : Fin n → K → ℤ),
    IsProjVarF V n → (∀ i, KH.GeneratedV F V (bs i)) →
    0 ≤ GroundTheory.Heights₂.Heights.NumbersDVR.intNum F V bs
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


