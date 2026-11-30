-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_sum_sq_norm_pluckerCoord_eq_det_mul_conjTranspose_bc2a85d66d52
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T20:19:46.964805+00:00
-- url     : https://prove2.me/submissions/c9623bff-3876-4c57-a3c2-65cc32391533

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_1e.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PGramSumOfMinors
import Theorems.hex_47.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_orderEmbOfFin_map_castLEEmb_02db563eb4f1
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open Finset
open scoped ComplexConjugate Matrix
noncomputable section
namespace GroundTheory.Heights₂.Heights.FlagBundles
theorem _root_.solution (h0 : PluckerFrameChange.Statement)
    {l N : ℕ} (V : Matrix (Fin l) (Fin N) ℂ) :
    (((∑ I ∈ powersetCard l (univ : Finset (Fin N)), ‖pluckerCoord V I‖ ^ 2 : ℝ)) : ℂ) =
      (V * Vᴴ).det := by
  by_cases hl : l ≤ N
  · let g : Matrix (Fin N) (Fin N) ℂ :=
      Matrix.of fun k j => if h : j.val < l then star (V ⟨j.val, h⟩ k) else 0
    let I0 : Finset (Fin N) := (univ : Finset (Fin l)).map (Fin.castLEEmb hl)
    have hI0 : I0.card = l := by simp [I0]
    have hemb := orderEmbOfFin_map_castLEEmb hl hI0
    have key := h0 ℂ l N V g I0 hI0
    have lhs : pluckerCoord (V * g) I0 = (V * Vᴴ).det := by
      unfold pluckerCoord
      rw [dif_pos hI0]
      congr 1
      ext i j
      simp [I0, Matrix.mul_apply, hemb, g, Matrix.conjTranspose_apply]
    have rhs : ∀ J ∈ powersetCard l (univ : Finset (Fin N)),
        pluckerCoord V J * minorOn g l J I0 = ((‖pluckerCoord V J‖ ^ 2 : ℝ) : ℂ) := by
      intro J hJ
      have hJc : J.card = l := (mem_powersetCard.mp hJ).2
      have hm : minorOn g l J I0 = star (pluckerCoord V J) := by
        unfold minorOn pluckerCoord
        rw [dif_pos ⟨hJc, hI0⟩, dif_pos hJc, ← Matrix.det_conjTranspose]
        congr 1
        ext i j
        simp [I0, hemb, g, Matrix.conjTranspose_apply]
      rw [hm, Complex.star_def, RCLike.mul_conj]
      push_cast
      rfl
    rw [← lhs, key, Complex.ofReal_sum]
    exact (sum_congr rfl rhs).symm
  · rw [not_le] at hl
    have hE : powersetCard l (univ : Finset (Fin N)) = ∅ :=
      Finset.powersetCard_eq_empty.mpr (by simpa using hl)
    rw [hE, sum_empty, Complex.ofReal_zero, eq_comm]
    by_contra hd
    have hu : IsUnit (V * Vᴴ) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)
    have h1 := Matrix.rank_of_isUnit _ hu
    have h2 := (Matrix.rank_mul_le_left V Vᴴ).trans (Matrix.rank_le_width V)
    simp only [Fintype.card_fin] at h1
    omega
end GroundTheory.Heights₂.Heights.FlagBundles
