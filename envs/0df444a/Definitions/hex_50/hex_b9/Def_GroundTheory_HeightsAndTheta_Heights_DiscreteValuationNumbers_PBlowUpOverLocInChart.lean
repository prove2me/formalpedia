-- Prove2me | Definitions.hex_50.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpOverLocInChart
-- name    : GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpOverLocInChart
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T11:06:05.622609+00:00
-- url     : https://prove2.me/theorems/50b91ea7-c869-565a-8235-db6235ad20ad
-- title:
--   PBlow Up Over Loc In Chart
-- statement:
--   Definitions and structural lemmas for PBlow Up Over Loc In Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpOverLocInChart.lean

import Mathlib
import Definitions.hex_40.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpOverLocFiniteCut
import Definitions.hex_99.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpModel
import Definitions.hex_6d.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PHomLocRingMem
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
noncomputable section
universe u
namespace BlowUpOverLocInChart
section Graded
variable {R : Type*} [CommRing R] {κ : Type*} [DecidableEq κ] {E : κ → Type*}
end Graded
section Lift
variable {K : Type} [DecidableEq K] {ι : K → Type} {J : Type} {R : Type*} [CommRing R]
end Lift
end BlowUpOverLocInChart
end
end GroundTheory.Heights₂.Heights.NumbersDVR


