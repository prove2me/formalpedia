-- Prove2me | Definitions.hex_28.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinRootPolyNum
-- name    : GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinRootPolyNum
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T11:13:51.792761+00:00
-- url     : https://prove2.me/theorems/28cce5db-c00f-5cbd-9c22-3fd804dba823
-- title:
--   PTwin Root Poly Num
-- statement:
--   Definitions and structural lemmas for PTwin Root Poly Num, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinRootPolyNum.lean

import Mathlib
import Definitions.hex_44.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_InhabitFurther
import Definitions.hex_0c.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ClassListMapDomainPerm
import Definitions.hex_c9.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinPlainPairNum
import Definitions.hex_9c.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFlagIndependenceAlgebra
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
namespace RootPolynomialNumber
variable {K : Type} [DecidableEq K] {ι : K → Type}
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
end RootPolynomialNumber
end GroundTheory.Heights₂.Heights.NumbersDVR


