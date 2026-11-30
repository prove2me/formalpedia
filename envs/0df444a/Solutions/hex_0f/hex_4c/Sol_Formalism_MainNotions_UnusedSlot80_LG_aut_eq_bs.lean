-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.LG.aut_eq_bs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:54:12.111353+00:00
-- url     : https://prove2.me/submissions/33fdb11e-b125-42c6-9877-dd6be1dddec7

import Mathlib
import Definitions.hex_a3.hex_31.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorLevelsOfGrading
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Definitions.hex_d9.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorLevelsUnramifiedStatement
import Theorems.hex_72.hex_d7.Thm_Formalism_MainNotions_UnusedSlot80_LG_coeff_bs
import Theorems.hex_0d.hex_90.Thm_Formalism_MainNotions_UnusedSlot80_LG_bs_natMul
import Theorems.hex_bf.hex_8f.Thm_Formalism_MainNotions_UnusedSlot80_LG_func_unique
import Theorems.hex_a3.hex_a5.Thm_Formalism_MainNotions_UnusedSlot80_LG_phi_bs
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LG
open PowerSeries
variable {O : Type} [CommRing O]
open PowerSeries
variable {O : Type} [CommRing O] {R : Type} [CommRing R] [BinomialRing R] [Algebra R O]
variable [IsDomain O] [CharZero O]
variable (φ₀ τ : PowerSeries O →ₐ[O] PowerSeries O) (l : ℕ) (hl : 2 ≤ l)
  (hφ : φ₀ X = (1 + X) ^ l - 1)
include hl hφ
variable (hcomm : ∀ a, φ₀ (τ a) = τ (φ₀ a)) (h0 : constantCoeff (τ X) = 0)
include hcomm h0
namespace Formalism.MainNotions.UnusedSlot80.LG
theorem _root_.solution (c : R) (h1 : coeff 1 (τ X) = algebraMap R O c) : 1 + τ X = binomialSeries O c := by
  apply func_unique φ₀ l hl hφ
  · rw [map_add, map_one, h0, add_zero]
  · exact binomialSeries_constantCoeff c
  · rw [map_add, h1, coeff_bs, Ring.choose_one_right, coeff_one, if_neg (by omega), zero_add]
  · rw [map_add, map_one, hcomm, hφ, map_sub, map_pow, map_add, map_one]; ring
  · rw [phi_bs φ₀ l hl hφ, bs_natMul]
end Formalism.MainNotions.UnusedSlot80.LG
