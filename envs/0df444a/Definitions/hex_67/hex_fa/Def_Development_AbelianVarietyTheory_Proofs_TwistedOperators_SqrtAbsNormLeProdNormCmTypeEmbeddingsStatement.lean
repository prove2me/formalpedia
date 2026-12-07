-- Prove2me | Definitions.hex_67.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SqrtAbsNormLeProdNormCmTypeEmbeddingsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_SqrtAbsNormLeProdNormCmTypeEmbeddingsStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-07T21:08:16.542576+00:00
-- url     : https://prove2.me/theorems/67facaf0-e944-59ef-8e1c-9fe745927f87
-- title:
--   Sqrt Abs Norm Le Prod Norm Cm Type Embeddings Statement
-- statement:
--   Definitions and structural lemmas for Sqrt Abs Norm Le Prod Norm Cm Type Embeddings Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SqrtAbsNormLeProdNormCmTypeEmbeddingsStatement.lean

import Mathlib
import Definitions.hex_16.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SqrtAbsNormLeProdNormCmTypeEmbeddings
import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar


