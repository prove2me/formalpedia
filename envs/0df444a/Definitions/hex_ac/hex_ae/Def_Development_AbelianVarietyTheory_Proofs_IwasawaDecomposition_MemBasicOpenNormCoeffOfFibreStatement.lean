-- Prove2me | Definitions.hex_ac.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemBasicOpenNormCoeffOfFibreStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemBasicOpenNormCoeffOfFibreStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T14:17:21.227452+00:00
-- url     : https://prove2.me/theorems/acae6877-940a-52c4-a259-7fa611722e4f
-- title:
--   Mem Basic Open Norm Coeff Of Fibre Statement
-- statement:
--   Definitions and structural lemmas for Mem Basic Open Norm Coeff Of Fibre Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemBasicOpenNormCoeffOfFibreStatement.lean

import Mathlib
import Definitions.hex_41.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemBasicOpenNormCoeffOfFibre
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecImageNonzeroLocus
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_e6.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraMapNormCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Polynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.NormalDescent


