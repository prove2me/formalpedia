-- Prove2me | Definitions.hex_2f.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LongElementEmbeddingNorm
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_LongElementEmbeddingNorm
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:06:31.701308+00:00
-- url     : https://prove2.me/theorems/2f9e93c8-6553-5ea9-80d0-996a533bb5e1
-- title:
--   Long Element Embedding Norm
-- statement:
--   Definitions and structural lemmas for Long Element Embedding Norm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LongElementEmbeddingNorm.lean

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_27.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormSqUnitaryEmbeddingOrthogonalStatement
import Definitions.hex_e7.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDecompSmulLatticeEmbeddingStatement
import Definitions.hex_67.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SqrtAbsNormLeProdNormCmTypeEmbeddingsStatement
import Definitions.hex_a4.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OneLeNormRationalTranslateStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.SepPer.LongSum
end GlobalTheory.SepPer.LongSum
end


