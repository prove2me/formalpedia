-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CFin.Ratio.ext_bnd
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:14:54.462169+00:00
-- url     : https://prove2.me/submissions/a833748c-7306-4676-bf50-31859b17905d

import Mathlib
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_3e.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabUpTo
import Definitions.hex_a4.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DeepConeWeightRatioBound
import Theorems.hex_62.hex_99.Thm_GlobalTheory_CompanionTheory_CFin_Ratio_ext_chain
import Theorems.hex_3f.hex_b9.Thm_GlobalTheory_CompanionTheory_CFin_Ratio_ext_pos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.CompanionTheory.CFin
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CFin GlobalTheory.CompanionTheory.CFin.Ratio
variable {r : ℕ} {c t₁ : ℝ} {t : Fin r → ℝ}
theorem solution (hc : 0 < c) (ht1 : 1 ≤ t₁) (ht : t ∈ cone r c) {i l : ℕ} (hil : i ≤ l) (hl : l ≤ r)
    (hS : ∀ j (hj : j < r), i ≤ j → j < l → (⟨j, hj⟩ : Fin r) ∉ deep t₁ t) :
    ext t i ≤ bnd r c t₁ * ext t l ∧ ext t l ≤ bnd r c t₁ * ext t i := by
  have hc' : 0 < min c 1 := lt_min hc one_pos
  have hp : 0 < (min c 1) ^ r := pow_pos hc' r
  have hp1 : (min c 1) ^ r ≤ 1 := pow_le_one₀ hc'.le (min_le_right _ _)
  have hR1 : 1 ≤ t₁ / (min c 1) ^ r := by rw [le_div_iff₀ hp]; nlinarith
  have hi : 1 ≤ (min c 1)⁻¹ := one_le_inv₀ hc' |>.mpr (min_le_right _ _)
  obtain ⟨h1, h2⟩ := ext_chain hc ht1 ht i (l - i) (by omega) (fun j hj a b => hS j hj a (by omega))
  rw [show i + (l - i) = l by omega] at h1 h2
  constructor
  · refine h1.trans (mul_le_mul_of_nonneg_right ?_ (ext_pos ht _).le)
    exact (pow_le_pow_right₀ hR1 (by omega)).trans (le_max_left _ _)
  · refine h2.trans (mul_le_mul_of_nonneg_right ?_ (ext_pos ht _).le)
    exact (pow_le_pow_right₀ hi (by omega)).trans (le_max_right _ _)
