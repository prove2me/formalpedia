-- Prove2me | Definitions.hex_97.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ProdNormGramRLeProdGramDet
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ProdNormGramRLeProdGramDet
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T03:41:42.035638+00:00
-- url     : https://prove2.me/theorems/97cba120-eb80-5647-a702-eee35e2fab43
-- title:
--   Prod Norm Gram RLe Prod Gram Det
-- statement:
--   Definitions and structural lemmas for Prod Norm Gram RLe Prod Gram Det, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ProdNormGramRLeProdGramDet.lean

import Mathlib
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_46.hex_cb.Def_Formalism_HarderNarasimhan_FinalCor
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DivisionValues
open scoped Matrix ComplexOrder
noncomputable section
namespace GlobalTheory
namespace GramPlacesCS
variable {K : Type} [Field K] [NumberField K] [StarRing K]
end GramPlacesCS
end GlobalTheory


