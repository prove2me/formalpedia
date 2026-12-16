-- Prove2me | Definitions.hex_86.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TripleUnitaryActionUnipotent
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_TripleUnitaryActionUnipotent
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T14:08:07.795923+00:00
-- url     : https://prove2.me/theorems/866e9905-47ee-57f0-836c-d89f47c2253a
-- title:
--   Triple Unitary Action Unipotent
-- statement:
--   Definitions and structural lemmas for Triple Unitary Action Unipotent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TripleUnitaryActionUnipotent.lean

import Mathlib
import Definitions.hex_3b.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRtensOp
import Definitions.hex_38.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DarbouxModelAlgebraicVectorsLeAdelicSchwartzStatement
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_22.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsAdelicUnitaryFactorFiniteSetOfPlacesStatement
import Definitions.hex_3d.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFinsetAdelicUnitaryPreservesLatticeAlmostAStatement
import Definitions.hex_8c.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteSupportUnitaryPointReplacesPureTensorFactoStatement
import Definitions.hex_53.hex_16.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeStabilizersFixVacuaFixesPureTensorLeftStatement
import Definitions.hex_ff.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnramifiedPlacesVacuumFixedStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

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
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
namespace GlobalTheory.LocActV
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.WeilM
end GlobalTheory.LocActV


