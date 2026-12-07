-- Prove2me | Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FirstMemberLieAlgebraPreservesPolynomialFockStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_FirstMemberLieAlgebraPreservesPolynomialFockStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T13:01:23.54215+00:00
-- url     : https://prove2.me/theorems/9ec5462d-d754-52c3-aa4c-f81786784395
-- title:
--   First Member Lie Algebra Preserves Polynomial Fock Statement
-- statement:
--   Definitions and structural lemmas for First Member Lie Algebra Preserves Polynomial Fock Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FirstMemberLieAlgebraPreservesPolynomialFockStatement.lean

import Mathlib
import Definitions.hex_5d.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FirstMemberLieAlgebraPreservesPolynomialFock
import Mathlib
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaEqB
import Definitions.hex_55.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsThetaSubGAlgDOne
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_ee.hex_89.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AlgAtLeAlgD
import Definitions.hex_3a.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelInfAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped TensorProduct
open scoped Matrix


