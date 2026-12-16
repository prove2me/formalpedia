-- Prove2me | Definitions.hex_52.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TripleGeometryUnitary
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_TripleGeometryUnitary
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:10:51.040768+00:00
-- url     : https://prove2.me/theorems/52cf68c0-a0bf-51ba-a22e-fce445dc3aca
-- title:
--   Triple Geometry Unitary
-- statement:
--   Definitions and structural lemmas for Triple Geometry Unitary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TripleGeometryUnitary.lean

import Mathlib
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaEqB
import Definitions.hex_85.hex_91.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsThetaSubSelf
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_d0.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HoweDualityFiniteOfUnitary
import Definitions.hex_61.hex_55.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatchedMapsGlobalSumStatement
import Definitions.hex_80.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatchedMapsLocalSumStatement
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HoweDualityRealPlacesTrivialCharFockLiftStatement
import Definitions.hex_40.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatchedMapsIntertwiningStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
namespace GlobalTheory.HoweEveryPlace
end GlobalTheory.HoweEveryPlace


