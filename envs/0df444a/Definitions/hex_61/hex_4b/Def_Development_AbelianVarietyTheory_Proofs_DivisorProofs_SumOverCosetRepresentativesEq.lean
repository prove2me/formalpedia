-- Prove2me | Definitions.hex_61.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumOverCosetRepresentativesEq
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumOverCosetRepresentativesEq
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T13:49:13.277719+00:00
-- url     : https://prove2.me/theorems/614b0880-d000-5aee-9ba3-eacb0874a2ea
-- title:
--   Sum Over Coset Representatives Eq
-- statement:
--   Definitions and structural lemmas for Sum Over Coset Representatives Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumOverCosetRepresentativesEq.lean

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_bc.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumUnderAdelicPairModulusOne
import Definitions.hex_c6.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpanRationalTranslatesVacuum
import Definitions.hex_a3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApplyAt0Smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField Polynomial
open scoped Pointwise nonZeroDivisors
open Formalism.L2.Host (HChar embTau)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.FunObj GlobalTheory.FunObj.SqNum
noncomputable section
namespace GlobalTheory.FunObj.SqNum.RepSum
end GlobalTheory.FunObj.SqNum.RepSum
namespace GlobalTheory.FunObj.SqNum
end GlobalTheory.FunObj.SqNum


