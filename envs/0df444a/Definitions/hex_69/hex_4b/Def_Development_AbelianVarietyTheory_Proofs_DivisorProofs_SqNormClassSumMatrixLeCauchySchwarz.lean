-- Prove2me | Definitions.hex_69.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SqNormClassSumMatrixLeCauchySchwarz
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SqNormClassSumMatrixLeCauchySchwarz
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T23:53:42.324383+00:00
-- url     : https://prove2.me/theorems/694b1cc2-a29f-5009-9ca6-479b2a27a834
-- title:
--   Sq Norm Class Sum Matrix Le Cauchy Schwarz
-- statement:
--   Definitions and structural lemmas for Sq Norm Class Sum Matrix Le Cauchy Schwarz, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SqNormClassSumMatrixLeCauchySchwarz.lean

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_7a.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAtInvNatSmulSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ColNorms.SumBound
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
variable {K : Type} [Field K] [NumberField K] [StarRing K]
end GlobalTheory.ColNorms.SumBound


