-- Prove2me | Definitions.hex_17.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PolynomialFockSpaceStableMulTracePairingStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_PolynomialFockSpaceStableMulTracePairingStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T17:58:27.836159+00:00
-- url     : https://prove2.me/theorems/1784fe38-822a-59a3-b90d-effa912bd653
-- title:
--   Polynomial Fock Space Stable Mul Trace Pairing Statement
-- statement:
--   Definitions and structural lemmas for Polynomial Fock Space Stable Mul Trace Pairing Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PolynomialFockSpaceStableMulTracePairingStatement.lean

import Mathlib
import Definitions.hex_50.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PolynomialFockSpaceStableMulTracePairing
import Mathlib
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaEqB
import Definitions.hex_85.hex_91.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsThetaSubSelf
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairInfApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix
open scoped Classical


