-- Prove2me | Definitions.hex_22.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutContraction
-- name    : GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutContraction
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T00:04:30.993181+00:00
-- url     : https://prove2.me/theorems/2290f4f2-0eb0-5bcb-9ba0-9c5b166889f6
-- title:
--   PSegre Flag Cut Contraction
-- statement:
--   Definitions and structural lemmas for PSegre Flag Cut Contraction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutContraction.lean

import Mathlib
import Definitions.hex_4f.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagCutProjection
import Definitions.hex_04.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyCN
import Definitions.hex_cd.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_OfSteps
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
namespace SegreFlagCutContraction
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {K' : Type} [Fintype K'] [DecidableEq K'] {ι' : K' → Type} [∀ o, Fintype (ι' o)]
end SegreFlagCutContraction
end
end GroundTheory.Heights₂.Heights.NumbersDVR


