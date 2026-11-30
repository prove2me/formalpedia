-- Prove2me | Definitions.hex_26.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNeZeroHalfStandardAltFormConstOfExponentOn
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNeZeroHalfStandardAltFormConstOfExponentOn
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T11:15:44.192917+00:00
-- url     : https://prove2.me/theorems/2605b372-f820-49b1-af8e-d07dadf10d97
-- title:
--   Exists Ne Zero Half Standard Alt Form Const Of Exponent On
-- statement:
--   Definitions and structural lemmas for Exists Ne Zero Half Standard Alt Form Const Of Exponent On, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsNeZeroHalfStandardAltFormConstOfExponentOn.lean

import Mathlib
import Definitions.hex_5b.hex_24.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DualRestrictSurjectiveOfIsTorsionFreeQuotient
import Definitions.hex_3e.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_BaseOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Function
namespace GlobalTheory
section General
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
end General
section ZMod
variable {n k : ℕ}
end ZMod
section LevelForm
open ReciprocityTheory.ChartRestriction.G.Out
end LevelForm
end GlobalTheory


