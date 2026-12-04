-- Prove2me | Definitions.hex_4b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIntertwinerSkewConjMemThetaFunctionsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIntertwinerSkewConjMemThetaFunctionsStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T14:42:35.345556+00:00
-- url     : https://prove2.me/theorems/4b7196b1-ac0b-5946-af54-d0128d047b34
-- title:
--   Lattice Intertwiner Skew Conj Mem Theta Functions Statement
-- statement:
--   Definitions and structural lemmas for Lattice Intertwiner Skew Conj Mem Theta Functions Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeIntertwinerSkewConjMemThetaFunctionsStatement.lean

import Mathlib
import Definitions.hex_54.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIntertwinerSkewConjMemThetaFunctions
import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_8f.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjSmulNeBot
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
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum GlobalTheory.NormSum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)


