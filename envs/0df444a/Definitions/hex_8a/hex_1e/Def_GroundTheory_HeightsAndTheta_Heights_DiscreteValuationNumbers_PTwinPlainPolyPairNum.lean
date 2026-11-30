-- Prove2me | Definitions.hex_8a.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinPlainPolyPairNum
-- name    : GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinPlainPolyPairNum
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T11:33:08.475628+00:00
-- url     : https://prove2.me/theorems/8a1e783a-093c-5dbe-b445-f966045426e2
-- title:
--   PTwin Plain Poly Pair Num
-- statement:
--   Definitions and structural lemmas for PTwin Plain Poly Pair Num, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinPlainPolyPairNum.lean

import Mathlib
import Definitions.hex_60.hex_39.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_InhabitMore
import Definitions.hex_c9.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinPlainPairNum
import Definitions.hex_9c.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFlagIndependenceAlgebra
import Theorems.hex_d6.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_rename_divDiff_eq_sum_ea3335a284c6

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
namespace GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
namespace plainPolynomialPairNumber
open plainPairNumber (term rename_divDiff_eq_sum)
variable {K : Type} [DecidableEq K] {ι : K → Type}
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
end plainPolynomialPairNumber
end GroundTheory.Heights₂.Heights.NumbersDVR


