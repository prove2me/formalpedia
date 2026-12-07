-- Prove2me | Definitions.hex_a4.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatchedMapsOrbitIdentityStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatchedMapsOrbitIdentityStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T18:28:48.356458+00:00
-- url     : https://prove2.me/theorems/a4fde69e-b441-5d66-8347-ba1123525034
-- title:
--   Matched Maps Orbit Identity Statement
-- statement:
--   Definitions and structural lemmas for Matched Maps Orbit Identity Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MatchedMapsOrbitIdentityStatement.lean

import Mathlib
import Definitions.hex_9f.hex_07.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatchedMapsOrbitIdentity
import Mathlib
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaEqB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_55.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsThetaSubGAlgDOne
import Definitions.hex_75.hex_73.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLieDerivativePolynomialFockSeesawStatement
import Definitions.hex_f6.hex_71.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLineOperatorPolynomialStatement
import Definitions.hex_9f.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedFinprodPureTensorAdelicSchwartzStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm GlobalTheory.SquareAgree


