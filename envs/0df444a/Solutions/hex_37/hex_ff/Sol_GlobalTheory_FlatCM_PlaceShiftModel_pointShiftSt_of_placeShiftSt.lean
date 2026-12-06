-- Prove2me | solution 1 for GlobalTheory.FlatCM.PlaceShiftModel.pointShiftSt_of_placeShiftSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:40:50.064424+00:00
-- url     : https://prove2.me/submissions/134cd07f-341b-437e-9755-ffde247ae48e

import Mathlib
import Definitions.hex_82.hex_80.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_PlaceShiftSt
import Definitions.hex_39.hex_08.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_PointShiftStOfPlaceShiftSt
import Theorems.hex_22.hex_81.Thm_GlobalTheory_FlatCM_PlaceShiftModel_exists_place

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
theorem _root_.solution (h : PlaceShiftSt) : PointShiftSt := by
  intro E _ _ _ H hH ℓ _ τ
  obtain ⟨w, hw⟩ := exists_place τ
  obtain ⟨κ₁, κ₂, hκ⟩ := h E H hH ℓ w
  exact ⟨κ₁, κ₂, hκ τ hw⟩
end GlobalTheory.FlatCM.PlaceShiftModel
