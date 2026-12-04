-- Prove2me | Definitions.hex_6a.hex_48.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsArchimedeanOneParamLineTransposeGramUnitarStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsArchimedeanOneParamLineTransposeGramUnitarStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T17:51:46.278658+00:00
-- url     : https://prove2.me/theorems/6a48d0b4-bbee-5eaf-a2ca-07675dcedc69
-- title:
--   Exists Archimedean One Param Line Transpose Gram Unitar Statement
-- statement:
--   Definitions and structural lemmas for Exists Archimedean One Param Line Transpose Gram Unitar Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsArchimedeanOneParamLineTransposeGramUnitarStatement.lean

import Mathlib
import Definitions.hex_5f.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsArchimedeanOneParamLineTransposeGramUnitar
import Mathlib
import Definitions.hex_3b.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRtensOp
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


