-- Prove2me | Definitions.hex_3c.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBottomPairBigMemberTwistedTuple
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBottomPairBigMemberTwistedTuple
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T22:46:10.115017+00:00
-- url     : https://prove2.me/theorems/3c0da416-eebc-5843-907d-0329c3b2253e
-- title:
--   Exists Bottom Pair Big Member Twisted Tuple
-- statement:
--   Definitions and structural lemmas for Exists Bottom Pair Big Member Twisted Tuple, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBottomPairBigMemberTwistedTuple.lean

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_3f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetVecEq
import Definitions.hex_bd.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormSqMulGaussianLatticeTranslateEqShifted
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsWeilOfVacuum
import Definitions.hex_b5.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemPrincipalCongruenceLevelSubgroupIffIntegralCo
import Definitions.hex_ce.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CongLevRelIndexLe
import Definitions.hex_64.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemBlockCongruenceLevelSubgroupIffStabilizerEntr
import Definitions.hex_e9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinsetLeftTransversalOfRelIndexNeZero
import Definitions.hex_4a.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumTransversalLeftTranslateInvariant
import Definitions.hex_cf.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitBlockCosetThetaVectorMemThetaFunctions
import Definitions.hex_0e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilFixesCosetVectorCongruentOneModIdealStatement
import Definitions.hex_73.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardThetaDatumEigenvectorBlockLevelStatement
import Definitions.hex_81.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardThetaDatumPresentationLevelNormStatement
import Definitions.hex_16.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsNormEqUnderOfIdemAt
import Definitions.hex_91.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeUNuInvEqOneOfCong
import Definitions.hex_a7.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModTSupConj
import Definitions.hex_75.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjSmulLeOfIsConjPl
import Definitions.hex_78.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ActAApply
import Definitions.hex_b8.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimeDvdAbsNormHalfDifferent
import Definitions.hex_af.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridConductorIdealCMIsCoprimeHalfDifferentStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum GlobalTheory.NormSum GlobalTheory.FunObj.StdDatum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
open GlobalTheory.SqTop (twPl Qn modT)
namespace GlobalTheory.FunObj.StdDatum.TwBig
variable {D : D7}
variable {T : Type} {L : LevCh D T} {sc : Consts}
end GlobalTheory.FunObj.StdDatum.TwBig
noncomputable section
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum GlobalTheory.NormSum GlobalTheory.FunObj.StdDatum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
open GlobalTheory.SqTop (twPl Qn modT)
namespace GlobalTheory.FunObj.StdDatum.TwBig
open GlobalTheory.FunObj.SqNum.NuCond GlobalTheory.Mem.Col2.SplitChar
end GlobalTheory.FunObj.StdDatum.TwBig
noncomputable section
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum GlobalTheory.NormSum GlobalTheory.FunObj.StdDatum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
open GlobalTheory.SqTop (twPl Qn modT)
namespace GlobalTheory.FunObj.StdDatum.TwBig
end GlobalTheory.FunObj.StdDatum.TwBig
noncomputable section
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum GlobalTheory.NormSum GlobalTheory.FunObj.StdDatum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
open GlobalTheory.SqTop (twPl Qn modT)
namespace GlobalTheory.FunObj.StdDatum
end GlobalTheory.FunObj.StdDatum
end


