-- Prove2me | Definitions.hex_18.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpHorizontalChartLength
-- name    : GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpHorizontalChartLength
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T00:57:47.311802+00:00
-- url     : https://prove2.me/theorems/18e349c0-e47d-4170-bb01-ce40a98484e7
-- title:
--   PBlow Up Horizontal Chart Length
-- statement:
--   Definitions and structural lemmas for PBlow Up Horizontal Chart Length, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpHorizontalChartLength.lean

import Mathlib
import Definitions.hex_ba.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpHorizontalMult
import Definitions.hex_d0.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpHorizontalSat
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
open MvPolynomial
universe u
noncomputable section
section ChartLength
variable {K : Type*} {ι : K → Type} {J : Type} {R : Type*} [CommRing R]
end ChartLength
end
end GroundTheory.Heights₂.Heights.NumbersDVR


