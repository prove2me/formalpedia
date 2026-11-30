-- Prove2me | Definitions.hex_b2.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_RingKrullDimLocalizationInt
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_RingKrullDimLocalizationInt
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T08:52:40.484745+00:00
-- url     : https://prove2.me/theorems/b2a0abdf-9ceb-5bff-a04f-8ffbc8d71574
-- title:
--   Ring Krull Dim Localization Int
-- statement:
--   Definitions and structural lemmas for Ring Krull Dim Localization Int, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/RingKrullDimLocalizationInt.lean

import Mathlib
import Definitions.hex_89.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsDimX
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PIntDomainDim
import Definitions.hex_df.hex_44.Def_ReciprocityTheory_CommutativeAlgebra_PolynomialHeights_HeightAddRingKrullDimQuotientMvPolynomialField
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
namespace GroundTheory.Heights₂.Heights
open Algebra MvPolynomial TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo (MRing IsArithVar)
end GroundTheory.Heights₂.Heights


