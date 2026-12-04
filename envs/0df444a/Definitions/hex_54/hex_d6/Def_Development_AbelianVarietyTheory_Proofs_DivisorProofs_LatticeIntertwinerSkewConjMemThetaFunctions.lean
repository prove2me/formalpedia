-- Prove2me | Definitions.hex_54.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIntertwinerSkewConjMemThetaFunctions
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIntertwinerSkewConjMemThetaFunctions
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T14:23:03.548705+00:00
-- url     : https://prove2.me/theorems/54d63d52-c39f-5838-b60f-e3ae61fe894f
-- title:
--   Lattice Intertwiner Skew Conj Mem Theta Functions
-- statement:
--   Definitions and structural lemmas for Lattice Intertwiner Skew Conj Mem Theta Functions, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeIntertwinerSkewConjMemThetaFunctions.lean

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_8f.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjSmulNeBot
import Definitions.hex_5b.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetVectorConjIsThetaSomeLevel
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
noncomputable section


