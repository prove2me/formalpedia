-- Prove2me | solution 1 for Formalism.MainNotions.FrameBoundFromBesselTorus.cf_ge_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:58:36.66903+00:00
-- url     : https://prove2.me/submissions/dc1db0d9-49a6-4388-b2fe-e913dbd2ce4e

import Definitions.hex_5a.hex_0c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BcWeightEqZeroOf
import Definitions.hex_97.hex_6c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrameFactorGe
import Theorems.hex_94.hex_da.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_frame_factor_ge
import Theorems.hex_ab.hex_7d.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_jacBig_one
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FrameBoundFromBesselTorus
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates
variable {r : ℕ} {κ τ : ℝ}
namespace Formalism.MainNotions.FrameBoundFromBesselTorus
theorem _root_.solution (hτ : 1 < τ) (Cf : ℝ) (A A₁ : (Fin r → ℂ) × ℂ → ENNReal) (K : ℝ) (hK : 0 < K)
    (h1 : ∀ p, A₁ (sBig r 1 τ p) ≤
      ENNReal.ofReal (K * (max τ τ⁻¹ ^ (Cf * ((2 * r + 2 : ℕ) : ℝ)))) * A p)
    (h2 : ∀ p, ENNReal.ofReal K * A p ≤
      ENNReal.ofReal (max τ τ⁻¹ ^ (Cf * ((2 * r + 2 : ℕ) : ℝ))) * A₁ (sBig r 1 τ p))
    (hint : ∫⁻ p, A₁ p = ENNReal.ofReal K * ∫⁻ p, A p) (h0 : ∫⁻ p, A p ≠ 0) (htop : ∫⁻ p, A p ≠ ⊤) :
    2 ≤ Cf := by
  have hτ0 : 0 < τ := by linarith
  have hmax : max τ τ⁻¹ = τ := max_eq_left (by
    have : τ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hτ
    linarith)
  rw [hmax] at h1 h2
  have hF : 0 ≤ τ ^ (Cf * ((2 * r + 2 : ℕ) : ℝ)) := Real.rpow_nonneg hτ0.le _
  have := (frame_factor_ge one_pos hτ0 A A₁ K _ hK hF h1 h2 hint h0 htop).1
  rw [jacBig_one, ← Real.rpow_natCast] at this
  have h := (Real.rpow_le_rpow_left_iff hτ).mp this
  push_cast at h
  have hr : (0 : ℝ) < 2 * r + 2 := by positivity
  nlinarith
end Formalism.MainNotions.FrameBoundFromBesselTorus
