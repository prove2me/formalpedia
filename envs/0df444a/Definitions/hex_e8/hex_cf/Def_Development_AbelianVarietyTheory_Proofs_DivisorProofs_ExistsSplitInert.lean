-- Prove2me | Definitions.hex_e8.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitInert
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitInert
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T19:22:07.031163+00:00
-- url     : https://prove2.me/theorems/e8cfa638-0bac-5be0-a3b7-874766b31a3d
-- title:
--   Exists Split Inert
-- statement:
--   Definitions and structural lemmas for Exists Split Inert, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSplitInert.lean

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_bc.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumUnderAdelicPairModulusOne
import Definitions.hex_c6.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpanRationalTranslatesVacuum
import Definitions.hex_a3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApplyAt0Smul
import Definitions.hex_89.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OddEigenvectorUniqueUpToUnit
import Definitions.hex_28.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFunctionRationalTranslateMemStatement
import Definitions.hex_85.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetVecMemThetaSpaceStatement
import Definitions.hex_61.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumOverCosetRepresentativesEq
import Definitions.hex_9a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilOperatorFixesCosetVector
import Definitions.hex_2b.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilOperatorFixesConjCosetVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField Polynomial
open scoped Pointwise nonZeroDivisors
open Formalism.L2.Host (HChar embTau)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.FunObj GlobalTheory.FunObj.SqNum
namespace GlobalTheory.FunObj.NormUniq
variable {D : D7}
variable {T : Type} {L : LevCh D T} {sc : Consts} (G : GridData L sc) (i j : Fin D.R.m)
end GlobalTheory.FunObj.NormUniq
namespace GlobalTheory.FunObj.NormUniq
variable {D : D7}
end GlobalTheory.FunObj.NormUniq
namespace GlobalTheory.FunObj.NormUniq
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} (G : GridData L sc) (i j : Fin D.R.m)
end GlobalTheory.FunObj.NormUniq


