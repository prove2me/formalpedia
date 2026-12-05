-- Prove2me | solution 1 for PositivityTheory.ThKF0.slice_dop
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:56:58.86034+00:00
-- url     : https://prove2.me/submissions/5aa6bfcf-df1d-42d3-8b76-fc82cf012884

import Definitions.hex_66.hex_20.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_AdaptC
import Definitions.hex_1e.hex_be.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_NormIteratedFDerivIdLeOneAdd
import Definitions.hex_8f.hex_6e.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ExistsGaussBox
import Theorems.hex_49.hex_28.Thm_PositivityTheory_Mix_Adapt_glue_add
import Theorems.hex_c6.hex_11.Thm_PositivityTheory_Mix_Adapt_glue_smul
import Theorems.hex_92.hex_d5.Thm_PositivityTheory_ThKF0_Lib_dop_apply
import Theorems.hex_83.hex_29.Thm_PositivityTheory_ThKF0_hcongr
import Theorems.hex_6d.hex_28.Thm_PositivityTheory_ThKF0_hd0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped SchwartzMap
open PositivityTheory PositivityTheory.ThKF0
open PositivityTheory.Mix.Adapt Lib
variable {A κ κ₀ κ₁ : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [Fintype κ] [Fintype κ₀] [Fintype κ₁] (ε : κ ≃ κ₀ ⊕ κ₁)
omit [Fintype κ₀]
theorem solution (f : 𝓢(κ → A, ℂ)) (g : 𝓢(κ₁ → A, ℂ)) (a : κ₀ → A) (h : ∀ y, g y = f (glue ε a y)) (L : (κ → A) →L[ℝ] ℝ)
    (L₁ : (κ₁ → A) →L[ℝ] ℝ) (hL : ∀ y, L (glue ε a y) = L₁ y) (v y : κ₁ → A) :
    dop (glue ε 0 v) L f (glue ε a y) = dop v L₁ g y := by
  rw [dop_apply, dop_apply, hL, h]
  congr 1
  refine (hd0 f _ _).unique ?_
  refine hcongr (hd0 g y v) (fun t => ?_) rfl
  rw [h, glue_smul, glue_add, smul_zero, add_zero]
