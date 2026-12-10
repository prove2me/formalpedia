-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CTFin.Slice1.Height.height_lev_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T12:18:16.780167+00:00
-- url     : https://prove2.me/submissions/b5e05f2d-cef0-4eb4-ba05-9c97f7955bb4

import Mathlib
import Definitions.hex_b8.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommuteRtOfMemZalg
import Definitions.hex_49.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModerateGrowthConvolutionIntegral
import Definitions.hex_11.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviEmbeddingHeightBound
import Theorems.hex_38.hex_00.Thm_GlobalTheory_CompanionTheory_CTFin_Slice1_Height_norm_lev_le
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.CompanionTheory.CTFin Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CTFin GlobalTheory.CompanionTheory.CTFin.Slice1 GlobalTheory.CompanionTheory.CTFin.Slice1.Height
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {r s : ℕ}
namespace GlobalTheory.CompanionTheory.CTFin.Slice1.Height
theorem _root_.solution (y : GL (Fin r) (Cinf E)) :
    height (lev (Cinf E) r s (y, 1)) ≤ 3 * height y := by
  have e : (lev (Cinf E) r s (y, 1))⁻¹ = lev (Cinf E) r s (y⁻¹, 1) := by
    rw [← map_inv, Prod.inv_mk, inv_one]
  have h1 := norm_lev_le (s := s) y
  have h2 := norm_lev_le (s := s) y⁻¹
  have n1 := norm_nonneg (toL y.val)
  have n2 := norm_nonneg (toL (y⁻¹).val)
  unfold height
  rw [e]
  linarith
end GlobalTheory.CompanionTheory.CTFin.Slice1.Height
