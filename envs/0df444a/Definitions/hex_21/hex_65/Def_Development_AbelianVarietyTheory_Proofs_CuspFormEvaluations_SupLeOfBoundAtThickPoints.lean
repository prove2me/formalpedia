-- Prove2me | Definitions.hex_21.hex_65.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SupLeOfBoundAtThickPoints
-- name    : Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SupLeOfBoundAtThickPoints
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-02T10:36:22.840643+00:00
-- url     : https://prove2.me/theorems/2165265c-5fa9-5f04-997b-88283178cb62
-- title:
--   Sup Le Of Bound At Thick Points
-- statement:
--   Definitions and structural lemmas for Sup Le Of Bound At Thick Points, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/SupLeOfBoundAtThickPoints.lean

import Mathlib
import Definitions.hex_74.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MaxBoundPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory
open NumberField ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end GlobalTheory


