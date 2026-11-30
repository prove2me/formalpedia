-- Prove2me | solution 1 for Formalism.L2.SG.WuDecayPf.one_le_opn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:08:07.45482+00:00
-- url     : https://prove2.me/submissions/fba83389-1989-4027-b8e9-3a96d0d3ca3a

import Mathlib
import Definitions.hex_a1.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_WuDecay
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Theorems.hex_81.hex_fb.Thm_Formalism_L2_SG_WuDecayPf_real_key
import Theorems.hex_6b.hex_8c.Thm_Formalism_REAL_Jm_conjTranspose
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.WuDecay
open scoped InnerProductSpace ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.WuDecayPf
variable {D : D7} (X : HidaSetting D)
set_option maxHeartbeats 400000
namespace Formalism.L2.SG.WuDecayPf
theorem _root_.solution {n : ℕ} {ε : Fin n → Bool} (hn : 0 < n) (g : Formalism.REAL.UJ ε) : 1 ≤ opn (uMat g) := by
  have hg : star (uMat g) * Formalism.REAL.Jm ε * uMat g = Formalism.REAL.Jm ε := g.2
  have hid : Formalism.REAL.Jm ε * (star (uMat g) * Formalism.REAL.Jm ε * uMat g) = 1 := by
    rw [hg, Formalism.REAL.Jm_mul_self]
  have hJ : star (Formalism.REAL.Jm ε) * Formalism.REAL.Jm ε = 1 := by
    rw [Matrix.star_eq_conjTranspose, Formalism.REAL.Jm_conjTranspose, Formalism.REAL.Jm_mul_self]
  have h1 := congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)) hid
  have h2 := congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)) hJ
  rw [map_mul, map_mul, map_mul, map_star, map_one] at h1
  rw [map_mul, map_star, map_one] at h2
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hS : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) (Formalism.REAL.Jm ε)‖ ≤ 1 := by
    have h3 := CStarRing.norm_star_mul_self (x := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) (Formalism.REAL.Jm ε))
    rw [h2, norm_one] at h3
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) (Formalism.REAL.Jm ε))]
  have h5 := congrArg norm h1
  rw [norm_one] at h5
  have h6 := norm_mul_le (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) (Formalism.REAL.Jm ε))
    (star (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) (uMat g)) *
      Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) (Formalism.REAL.Jm ε) * Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) (uMat g))
  have h7 := norm_mul_le (star (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) (uMat g)) *
      Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) (Formalism.REAL.Jm ε)) (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) (uMat g))
  have h8 := norm_mul_le (star (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) (uMat g)))
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) (Formalism.REAL.Jm ε))
  rw [norm_star] at h8
  rw [h5] at h6
  have ha0 := norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) (uMat g))
  have hb0 := norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) (Formalism.REAL.Jm ε))
  unfold opn
  generalize ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) (uMat g)‖ = a at *
  generalize ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) (Formalism.REAL.Jm ε)‖ = b at *
  generalize ‖star (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) (uMat g)) *
      Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) (Formalism.REAL.Jm ε)‖ = c at *
  generalize ‖star (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) (uMat g)) *
      Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) (Formalism.REAL.Jm ε) * Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) (uMat g)‖ = d at *
  exact real_key a b ha0 hb0 hS
    (h6.trans (mul_le_mul_of_nonneg_left (h7.trans (mul_le_mul_of_nonneg_right h8 ha0)) hb0))
end Formalism.L2.SG.WuDecayPf
