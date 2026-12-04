-- Prove2me | Definitions.hex_79.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SmallEntriesAndStringsAvoidExcludedNormPowersStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SmallEntriesAndStringsAvoidExcludedNormPowersStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T17:12:08.020548+00:00
-- url     : https://prove2.me/theorems/7954f502-409c-5fd1-b076-407e93854a3d
-- title:
--   Small Entries And Strings Avoid Excluded Norm Powers Statement
-- statement:
--   Definitions and structural lemmas for Small Entries And Strings Avoid Excluded Norm Powers Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SmallEntriesAndStringsAvoidExcludedNormPowersStatement.lean

import Mathlib
import Definitions.hex_3d.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SmallEntriesAndStringsAvoidExcludedNormPowers
import Definitions.hex_72.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ParBoundW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto
attribute [local instance] Formalism.BasicNotions.Host.cmStar


