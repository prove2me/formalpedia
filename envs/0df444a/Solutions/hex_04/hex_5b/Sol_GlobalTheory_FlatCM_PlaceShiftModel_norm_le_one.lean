-- Prove2me | solution 1 for GlobalTheory.FlatCM.PlaceShiftModel.norm_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:34:51.630718+00:00
-- url     : https://prove2.me/submissions/3b53c22b-32dc-42d4-a114-e862c267b40d

import Mathlib
import Definitions.hex_82.hex_80.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_PlaceShiftSt
import Definitions.hex_39.hex_08.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_PointShiftStOfPlaceShiftSt
import Theorems.hex_27.hex_7e.Thm_GlobalTheory_HTLat_algebraMap_embO
import Theorems.hex_18.hex_1a.Thm_GlobalTheory_PadicComplexHost_mem_iff_norm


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
open GlobalTheory GlobalTheory.FlatCM GlobalTheory.FlatCM.PlaceShiftModel
open NumberField IsDedekindDomain GlobalTheory.CompHt GlobalTheory.HTLat
variable {E : Type} [Field E] [NumberField E] {ℓ : ℕ} [Fact ℓ.Prime]
namespace GlobalTheory.FlatCM.PlaceShiftModel
theorem _root_.solution (τ : E →+* ℂ_[ℓ]) (a : 𝓞 E) : ‖τ (a : E)‖ ≤ 1 := by
  rw [← algebraMap_embO (PadicComplexInt.integers ℓ) τ a]
  exact (GlobalTheory.PadicComplexHost.mem_iff_norm _ _).1 (Subtype.prop _)
end GlobalTheory.FlatCM.PlaceShiftModel
