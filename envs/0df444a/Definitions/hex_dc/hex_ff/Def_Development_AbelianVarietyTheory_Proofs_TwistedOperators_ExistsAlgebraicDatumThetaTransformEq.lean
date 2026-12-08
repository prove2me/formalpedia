-- Prove2me | Definitions.hex_dc.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsAlgebraicDatumThetaTransformEq
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsAlgebraicDatumThetaTransformEq
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-08T17:30:51.975743+00:00
-- url     : https://prove2.me/theorems/dcff0e58-59a3-58b9-b473-e28e4080b763
-- title:
--   Exists Algebraic Datum Theta Transform Eq
-- statement:
--   Definitions and structural lemmas for Exists Algebraic Datum Theta Transform Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsAlgebraicDatumThetaTransformEq.lean

import Mathlib
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaEqB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_a1.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalDarbouxOrientedPairTransportStatement
import Definitions.hex_ad.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumTransportAdelicSchwartzThetaTrans
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_fd.hex_71.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsGaussEqZero
import Definitions.hex_3d.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVacuumEquationsTransferSchroedingerDatumStatement
import Definitions.hex_7b.hex_00.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemGaussianVacuaSpanOfVacuumEquationsStatement
import Definitions.hex_de.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockPolynomialTmulSchwartzBruhatMemAlgebraicDataStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm GlobalTheory.SquareAgree
namespace GlobalTheory.VacDatum
end GlobalTheory.VacDatum
end


