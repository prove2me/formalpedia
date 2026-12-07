-- Prove2me | Definitions.hex_c6.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeLowerBlockVectorEqTranslateKernelDatum
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeLowerBlockVectorEqTranslateKernelDatum
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T19:10:19.618666+00:00
-- url     : https://prove2.me/theorems/c6a5c19d-a80e-549a-9231-28cf9a576d98
-- title:
--   Free Lower Block Vector Eq Translate Kernel Datum
-- statement:
--   Definitions and structural lemmas for Free Lower Block Vector Eq Translate Kernel Datum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FreeLowerBlockVectorEqTranslateKernelDatum.lean

import Mathlib
import Definitions.hex_b2.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KerDatTuple
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_36.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDeltaDelAtOwnAt
import Definitions.hex_27.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeLowerBlockVectorMultipleKernelTranslateStatement
import Definitions.hex_b0.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypePlacesDatumMoveToFullRankStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.IndefR.Datum Formalism.IndefR.Lev
open GlobalTheory.FormTies GlobalTheory.OnTies GlobalTheory.TraceClassRank
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OnCmp GlobalTheory.BigOn GlobalTheory.RealIndexBound
namespace GlobalTheory.FreeBlockMove
end GlobalTheory.FreeBlockMove


