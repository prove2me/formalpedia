-- Prove2me | Definitions.hex_db.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PolynomialMatchZeroIffPureTensorImageZeroStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_PolynomialMatchZeroIffPureTensorImageZeroStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:09:44.418586+00:00
-- url     : https://prove2.me/theorems/dbab3012-f565-518d-abb4-30ec40e0db30
-- title:
--   Polynomial Match Zero Iff Pure Tensor Image Zero Statement
-- statement:
--   Definitions and structural lemmas for Polynomial Match Zero Iff Pure Tensor Image Zero Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PolynomialMatchZeroIffPureTensorImageZeroStatement.lean

import Mathlib
import Definitions.hex_d3.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PolynomialMatchZeroIffPureTensorImageZero
import Mathlib
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaEqB
import Definitions.hex_85.hex_91.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsThetaSubSelf
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_ff.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PolMatchLinear
import Definitions.hex_90.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SumPureMemAlgD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped TensorProduct


