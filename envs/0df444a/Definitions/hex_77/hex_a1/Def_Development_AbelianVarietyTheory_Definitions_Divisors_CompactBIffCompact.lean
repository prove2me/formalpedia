-- Prove2me | Definitions.hex_77.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CompactBIffCompact
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_CompactBIffCompact
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T22:36:43.632383+00:00
-- url     : https://prove2.me/theorems/77a13c37-8eea-5322-8be4-4a5f5f153365
-- title:
--   Compact BIff Compact
-- statement:
--   Definitions and structural lemmas for Compact BIff Compact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/CompactBIffCompact.lean

import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Theorems.hex_e3.hex_4a.Thm_GlobalTheory_UPel_HT_Datum_IsSimple_compact
import Theorems.hex_69.hex_cf.Thm_GlobalTheory_UPel_HT_Datum_compact_of_a_eq_zero
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_UPel_HT_Datum_not_compact_of_m_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.UPel.HT
variable {p : ℕ} [Fact p.Prime]
def Datum.CompactB (D : Datum p) : Prop := 2 * D.a < Module.finrank ℚ D.F ∨ (D.IsDivision ∧ D.n < 2 * D.m)
theorem Datum.compactB_iff_compact (D : Datum p) : D.CompactB ↔ D.Compact := Iff.rfl
example (D : Datum p) (h : D.a = 0) : D.CompactB := D.compactB_iff_compact.2 (D.compact_of_a_eq_zero h)
example (D : Datum p) (h : D.IsSimple) : D.CompactB := D.compactB_iff_compact.2 h.compact
example (D : Datum p) (hm : D.m = 1) (hn : 2 ≤ D.n) (ha : Module.finrank ℚ D.F ≤ 2 * D.a) : ¬ D.CompactB :=
  fun h => D.not_compact_of_m_eq_one hm hn ha (D.compactB_iff_compact.1 h)
end GlobalTheory.UPel.HT


