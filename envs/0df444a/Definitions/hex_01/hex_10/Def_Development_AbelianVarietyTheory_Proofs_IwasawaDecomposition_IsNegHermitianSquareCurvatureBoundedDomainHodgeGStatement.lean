-- Prove2me | Definitions.hex_01.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNegHermitianSquareCurvatureBoundedDomainHodgeGStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNegHermitianSquareCurvatureBoundedDomainHodgeGStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T19:00:16.633486+00:00
-- url     : https://prove2.me/theorems/0110aace-1570-5793-bfec-633235ed519c
-- title:
--   Is Neg Hermitian Square Curvature Bounded Domain Hodge GStatement
-- statement:
--   Definitions and structural lemmas for Is Neg Hermitian Square Curvature Bounded Domain Hodge GStatement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsNegHermitianSquareCurvatureBoundedDomainHodgeGStatement.lean

import Mathlib
import Definitions.hex_c1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNegHermitianSquareCurvatureBoundedDomainHodgeG
import Mathlib
import Definitions.hex_8c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNegSqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MvPolynomial GlobalTheory.GoodMetric GlobalTheory.HermFrame GlobalTheory.PointFormSign
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ComplexOrder Topology


