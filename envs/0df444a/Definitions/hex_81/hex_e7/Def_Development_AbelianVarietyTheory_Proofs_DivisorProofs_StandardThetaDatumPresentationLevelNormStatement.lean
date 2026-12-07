-- Prove2me | Definitions.hex_81.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardThetaDatumPresentationLevelNormStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardThetaDatumPresentationLevelNormStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T22:16:37.649284+00:00
-- url     : https://prove2.me/theorems/81e7f0ba-85e2-572b-a1ef-a60bdef17802
-- title:
--   Standard Theta Datum Presentation Level Norm Statement
-- statement:
--   Definitions and structural lemmas for Standard Theta Datum Presentation Level Norm Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardThetaDatumPresentationLevelNormStatement.lean

import Mathlib
import Definitions.hex_cc.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardThetaDatumPresentationLevelNorm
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


