-- Prove2me | Definitions.hex_f7.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormCoefficientIdealMapCompleteDvrEqProdLifts
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormCoefficientIdealMapCompleteDvrEqProdLifts
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T06:23:07.023214+00:00
-- url     : https://prove2.me/theorems/f7839335-63a5-5b15-910f-ee7dc04dd900
-- title:
--   Norm Coefficient Ideal Map Complete Dvr Eq Prod Lifts
-- statement:
--   Definitions and structural lemmas for Norm Coefficient Ideal Map Complete Dvr Eq Prod Lifts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormCoefficientIdealMapCompleteDvrEqProdLifts.lean

import Mathlib
import Definitions.hex_03.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonUnitAt
import Definitions.hex_ab.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationTransferModels
import Definitions.hex_12.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormIdeal
import Definitions.hex_e5.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanCoeffProdLinearStatement
import Definitions.hex_25.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAlgebraSplittingNormFormStatement
import Definitions.hex_f4.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftToCompleteDvrOfFiniteStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LocM


