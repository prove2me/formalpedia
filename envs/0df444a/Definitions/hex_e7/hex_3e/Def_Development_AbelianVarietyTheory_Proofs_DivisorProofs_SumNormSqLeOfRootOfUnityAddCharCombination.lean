-- Prove2me | Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumNormSqLeOfRootOfUnityAddCharCombination
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumNormSqLeOfRootOfUnityAddCharCombination
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T13:43:20.25046+00:00
-- url     : https://prove2.me/theorems/e73e8dc8-002c-5d61-8f1a-09b14f997e20
-- title:
--   Sum Norm Sq Le Of Root Of Unity Add Char Combination
-- statement:
--   Definitions and structural lemmas for Sum Norm Sq Le Of Root Of Unity Add Char Combination, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumNormSqLeOfRootOfUnityAddCharCombination.lean

import Mathlib
import Definitions.hex_3f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetVecEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum GlobalTheory.NormSum GlobalTheory.FunObj.StdDatum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
namespace GlobalTheory.ParsevalRootsOfUnity
end GlobalTheory.ParsevalRootsOfUnity


