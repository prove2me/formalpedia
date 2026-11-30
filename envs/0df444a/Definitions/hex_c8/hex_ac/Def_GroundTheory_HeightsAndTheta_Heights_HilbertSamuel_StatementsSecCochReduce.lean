-- Prove2me | Definitions.hex_c8.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecCochReduce
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecCochReduce
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T16:16:49.437059+00:00
-- url     : https://prove2.me/theorems/c8ac06aa-e738-521e-bd66-678f30a11e62
-- title:
--   Statements Sec Coch Reduce
-- statement:
--   Definitions and structural lemmas for Statements Sec Coch Reduce, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsSecCochReduce.lean

import Mathlib
import Definitions.hex_50.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsReductionComplex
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
def SecCochReduce.Statement : Prop :=
  ∀ (K : Type) [Fintype K] [LinearOrder K] (ι : K → Type) [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
    (Ω : Type) [Field Ω] (y : (Σ k, ι k) → Ω) (p : ℕ) (a : K → ℤ),
    ∀ s ∈ chartLat y a 1,
      FibreReduction.redCoch y p 0 (GenOnFibres.secCoch y ℤ s a) = GenOnFibres.secCoch y (ZMod p) s a
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


