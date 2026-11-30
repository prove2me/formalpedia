-- Prove2me | Definitions.hex_39.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_RegWeightLevi
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_RegWeightLevi
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T12:32:38.234209+00:00
-- url     : https://prove2.me/theorems/3907c1fe-af9c-503e-8058-6fea1c3b3096
-- title:
--   Reg Weight Levi
-- statement:
--   Definitions and structural lemmas for Reg Weight Levi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/RegWeightLevi.lean

import Mathlib
import Definitions.hex_7c.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_CpRegPhRegOfNonneg
import Definitions.hex_d8.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_Assembly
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
  {P : Ideal (MRing ι)} {d : ℕ} {M : CxModel P d} {Xo : Set ((Σ k, ι k) → ℂ)} {A : HermLine ι}
end GroundTheory.Heights₂.Heights.LowerBoundFree


