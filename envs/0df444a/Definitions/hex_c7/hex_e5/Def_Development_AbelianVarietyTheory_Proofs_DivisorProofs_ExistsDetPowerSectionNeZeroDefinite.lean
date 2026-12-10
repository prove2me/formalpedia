-- Prove2me | Definitions.hex_c7.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDetPowerSectionNeZeroDefinite
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDetPowerSectionNeZeroDefinite
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T09:49:56.974654+00:00
-- url     : https://prove2.me/theorems/c7e5729a-2ea8-5cc6-88f6-65af6b66f7cc
-- title:
--   Exists Det Power Section Ne Zero Definite
-- statement:
--   Definitions and structural lemmas for Exists Det Power Section Ne Zero Definite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDetPowerSectionNeZeroDefinite.lean

import Mathlib
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Definitions.hex_c0.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_SmallUnipotentElements
import Definitions.hex_5d.hex_05.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_FreeBallIffOfDimXEqZero
import Theorems.hex_97.hex_de.Thm_GlobalTheory_IsLogBounded_det
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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
open NumberField Module ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds GlobalTheory.ShareOn
open scoped ComplexConjugate
namespace GlobalTheory.DefConst
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
def detPow (Ψ : Finset (E →+* ℂ)) (a : ℤ) (x : Frame Ψ r) : ℂ := ∏ τ, (mat x τ).det ^ a
end GlobalTheory.DefConst


