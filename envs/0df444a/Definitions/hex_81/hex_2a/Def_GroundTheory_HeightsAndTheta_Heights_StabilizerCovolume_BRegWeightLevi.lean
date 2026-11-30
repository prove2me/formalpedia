-- Prove2me | Definitions.hex_81.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_BRegWeightLevi
-- name    : GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_BRegWeightLevi
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T12:32:52.386132+00:00
-- url     : https://prove2.me/theorems/812adf14-de41-51ed-95d8-22b3e8a17054
-- title:
--   BReg Weight Levi
-- statement:
--   Definitions and structural lemmas for BReg Weight Levi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/BRegWeightLevi.lean

import Mathlib
import Definitions.hex_7c.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_CpRegPhRegOfNonneg
import Definitions.hex_14.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PBoundedGlue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open Filter Topology Metric ReciprocityTheory.ChartRestriction.G.Geo
open ReciprocityTheory.AnForm (levi)
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {P : Ideal (MRing ι)} {d : ℕ} {M : CxModel P d} {Xo : Set ((Σ k, ι k) → ℂ)} {a : K → ℤ}
  {w : ((Σ k, ι k) → ℂ) → ℝ}
end GroundTheory.Heights₂.Heights.LowerBoundFree


