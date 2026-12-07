-- Prove2me | Definitions.hex_45.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardLatticeTranslateUnitVectorVacuumExpansio
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardLatticeTranslateUnitVectorVacuumExpansio
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T20:12:43.084687+00:00
-- url     : https://prove2.me/theorems/45b1883f-1759-5e2b-8a83-e335d51be187
-- title:
--   Standard Lattice Translate Unit Vector Vacuum Expansio
-- statement:
--   Definitions and structural lemmas for Standard Lattice Translate Unit Vector Vacuum Expansio, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardLatticeTranslateUnitVectorVacuumExpansio.lean

import Mathlib
import Definitions.hex_3f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetVecEq
import Definitions.hex_3e.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualSkewIdealLatticeIsSelfDualStatement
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
noncomputable section
namespace GlobalTheory.FunObj.TransExp
end GlobalTheory.FunObj.TransExp


