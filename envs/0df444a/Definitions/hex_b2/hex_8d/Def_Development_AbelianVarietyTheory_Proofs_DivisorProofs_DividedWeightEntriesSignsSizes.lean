-- Prove2me | Definitions.hex_b2.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedWeightEntriesSignsSizes
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedWeightEntriesSignsSizes
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T10:59:38.012399+00:00
-- url     : https://prove2.me/theorems/b28d1783-bd99-5222-8d55-61b18763e693
-- title:
--   Divided Weight Entries Signs Sizes
-- statement:
--   Definitions and structural lemmas for Divided Weight Entries Signs Sizes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DividedWeightEntriesSignsSizes.lean

import Mathlib
import Definitions.hex_31.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DividedWeightUnique
import Definitions.hex_e8.hex_c3.Def_Formalism_MeanHeightDescent_CovolumeFullAssemblyWeighted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.L2.Indef.Tree NumberField GlobalTheory.MeanTop
namespace GlobalTheory.MeanTop.Wts
variable {ι : Type} {N : ℕ} (W : Wts ι N)
end GlobalTheory.MeanTop.Wts
namespace GlobalTheory.MeanTop
end GlobalTheory.MeanTop


