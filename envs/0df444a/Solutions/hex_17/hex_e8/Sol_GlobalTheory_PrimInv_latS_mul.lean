-- Prove2me | solution 1 for GlobalTheory.PrimInv.latS_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:00:58.458036+00:00
-- url     : https://prove2.me/submissions/0eebb66b-9a08-43ba-8581-225e161d9c84

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_6d.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationSubringNonunitsPowModEqZeroStatement
import Definitions.hex_30.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimitiveHahnSeriesInvertibleModPrimePow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.PrimInv
variable {Ω : Type} [Field Ω]
variable {L : ℕ}
namespace GlobalTheory.PrimInv
theorem _root_.solution {Y Z : HahnSeries ℚ Ω} (hY : LatS L Y) (hZ : LatS L Z) : LatS L (Y * Z) := by
  intro r hr
  rw [HahnSeries.coeff_mul] at hr
  obtain ⟨ij, hij, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr
  rw [Finset.mem_addAntidiagonal] at hij
  obtain ⟨h1, h2, h3⟩ := hij
  obtain ⟨a, ha⟩ := hY _ ((HahnSeries.mem_support _ _).1 h1)
  obtain ⟨b, hb⟩ := hZ _ ((HahnSeries.mem_support _ _).1 h2)
  exact ⟨a + b, by rw [← h3, add_mul, ha, hb]; push_cast; ring⟩
end GlobalTheory.PrimInv
