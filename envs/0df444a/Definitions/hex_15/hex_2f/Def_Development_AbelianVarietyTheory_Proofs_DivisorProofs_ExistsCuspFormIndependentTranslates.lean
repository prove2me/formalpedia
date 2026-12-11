-- Prove2me | Definitions.hex_15.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCuspFormIndependentTranslates
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCuspFormIndependentTranslates
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T17:01:44.335854+00:00
-- url     : https://prove2.me/theorems/152f2f66-9514-5e89-ae2b-add363084334
-- title:
--   Exists Cusp Form Independent Translates
-- statement:
--   Definitions and structural lemmas for Exists Cusp Form Independent Translates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCuspFormIndependentTranslates.lean

import Mathlib
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Definitions.hex_c0.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_SmallUnipotentElements
import Definitions.hex_37.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBalancedFrameCMUnitaryProofStatement
import Definitions.hex_8e.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCuspFormNonzeroAtOneLiftStatement
import Definitions.hex_7d.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_BoundedSectionAlgebra
import Definitions.hex_96.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_DetSubUpper
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Module ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds
open scoped Matrix
namespace GlobalTheory.TranslatesDet
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
section Two
variable {U C : Type} [Group U] [MulAction U C] (M : TwoLevels E r U C)
end Two
end GlobalTheory.TranslatesDet
namespace GlobalTheory.TranslatesDet
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable {U C : Type} [Group U] [MulAction U C] (M : TwoLevels E r U C)
end GlobalTheory.TranslatesDet


