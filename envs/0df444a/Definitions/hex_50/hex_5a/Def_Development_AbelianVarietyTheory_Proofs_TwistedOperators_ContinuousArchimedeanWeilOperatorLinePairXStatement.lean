-- Prove2me | Definitions.hex_50.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousArchimedeanWeilOperatorLinePairXStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousArchimedeanWeilOperatorLinePairXStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T20:05:25.057576+00:00
-- url     : https://prove2.me/theorems/505a2c37-0575-5d38-860a-dd439fe675bf
-- title:
--   Continuous Archimedean Weil Operator Line Pair XStatement
-- statement:
--   Definitions and structural lemmas for Continuous Archimedean Weil Operator Line Pair XStatement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContinuousArchimedeanWeilOperatorLinePairXStatement.lean

import Mathlib
import Definitions.hex_bf.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousArchimedeanWeilOperatorLinePairX
import Mathlib
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaEqB
import Definitions.hex_85.hex_91.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsThetaSubSelf
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairInfApply
import Definitions.hex_11.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicSchwartzNeZeroAtOrigin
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


