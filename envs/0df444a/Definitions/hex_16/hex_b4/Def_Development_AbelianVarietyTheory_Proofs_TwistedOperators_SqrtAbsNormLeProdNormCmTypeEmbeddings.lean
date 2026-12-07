-- Prove2me | Definitions.hex_16.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SqrtAbsNormLeProdNormCmTypeEmbeddings
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_SqrtAbsNormLeProdNormCmTypeEmbeddings
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-07T20:57:39.374486+00:00
-- url     : https://prove2.me/theorems/16b46abd-733f-5802-b253-343b60388f4b
-- title:
--   Sqrt Abs Norm Le Prod Norm Cm Type Embeddings
-- statement:
--   Definitions and structural lemmas for Sqrt Abs Norm Le Prod Norm Cm Type Embeddings, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SqrtAbsNormLeProdNormCmTypeEmbeddings.lean

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_47.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeCharInfinityEqCoeffMulHalfNormPow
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
namespace GlobalTheory.CMNorm
end GlobalTheory.CMNorm


