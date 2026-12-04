-- Prove2me | Definitions.hex_1d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinDimStableIsSumOfKTypes
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinDimStableIsSumOfKTypes
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T21:03:31.387735+00:00
-- url     : https://prove2.me/theorems/1dc8cc8b-1e7b-5f48-8b4d-ccb263479d3a
-- title:
--   Fin Dim Stable Is Sum Of KTypes
-- statement:
--   Definitions and structural lemmas for Fin Dim Stable Is Sum Of KTypes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinDimStableIsSumOfKTypes.lean

import Mathlib
import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_3d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactTypeInCompactStableSubmodule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ChartRestriction.DS
open scoped InnerProductSpace Matrix
namespace GlobalTheory.PsCo.PcEF
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
end GlobalTheory.PsCo.PcEF


