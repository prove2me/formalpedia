-- Prove2me | Definitions.hex_70.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsZeroCocycleSection
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsZeroCocycleSection
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T16:29:53.016853+00:00
-- url     : https://prove2.me/theorems/704192f7-4e93-5408-ad2f-9ae3cd6b7a43
-- title:
--   Statements Zero Cocycle Section
-- statement:
--   Definitions and structural lemmas for Statements Zero Cocycle Section, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsZeroCocycleSection.lean

import Mathlib
import Definitions.hex_c8.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecCochReduce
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
def ZeroCocycleSection.Statement : Prop :=
  ∀ (K : Type) [Fintype K] [LinearOrder K] (ι : K → Type) [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
    (Ω : Type) [Field Ω] (y : (Σ k, ι k) → Ω) (a : K → ℤ),
    ∀ v ∈ KH.cechZc ι (KH.quotPart ℤ (GenOnFibres.idealOver y ℤ)) a 0,
      ∃ s ∈ chartLat y a 1, GenOnFibres.secCoch y ℤ s a = v
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


