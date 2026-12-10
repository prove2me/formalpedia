-- Prove2me | Definitions.hex_f7.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoLevelCuspFormsRestrictHolInvariant
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoLevelCuspFormsRestrictHolInvariant
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T11:58:24.864419+00:00
-- url     : https://prove2.me/theorems/f76d75a1-6b7a-54ca-9227-ff7ca4049ef2
-- title:
--   Two Level Cusp Forms Restrict Hol Invariant
-- statement:
--   Definitions and structural lemmas for Two Level Cusp Forms Restrict Hol Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwoLevelCuspFormsRestrictHolInvariant.lean

import Mathlib
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Definitions.hex_c0.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_SmallUnipotentElements
import Definitions.hex_a5.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LactMemDomOfIsom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds GlobalTheory.ShareOn GlobalTheory.CuspEmb
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CuspEmb
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
end GlobalTheory.CuspEmb
end


