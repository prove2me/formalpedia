-- Prove2me | solution 1 for GroundTheory.Automorphic.Reduction.exists_norm_det_infAt_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:33:00.28138+00:00
-- url     : https://prove2.me/submissions/25be4790-cc61-40b9-91ec-494b7605ef42

import Mathlib
import Definitions.hex_25.hex_52.Def_GroundTheory_AutomorphicForms_NormDetDiagUnitsPosRealToUnits
import Definitions.hex_39.hex_12.Def_GroundTheory_AutomorphicForms_ReductionSplitting
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_0d.hex_82.Def_GroundTheory_AutomorphicForms_ReductionLocalVolume
import Definitions.hex_09.hex_a1.Def_GroundTheory_AutomorphicForms_Reduction
import Theorems.hex_10.hex_dc.Thm_GroundTheory_Automorphic_Reduction_exists_pos_bounds
import Theorems.hex_ba.hex_52.Thm_GroundTheory_Automorphic_Reduction_det_mul_mul
import Theorems.hex_c4.hex_1b.Thm_GroundTheory_Automorphic_Reduction_ideleModule_det_diagUnits_posIdele
import Theorems.hex_ef.hex_6f.Thm_GroundTheory_Automorphic_AdelicGLn_continuous_det
import Theorems.hex_9b.hex_13.Thm_GroundTheory_Automorphic_Reduction_continuous_infAt
import Theorems.hex_55.hex_d5.Thm_GroundTheory_Automorphic_Reduction_continuous_normDet
import Theorems.hex_96.hex_af.Thm_GroundTheory_Automorphic_Reduction_infAt_diagUnits_posIdele
import Theorems.hex_53.hex_e7.Thm_GroundTheory_Automorphic_Reduction_infAt_mul
import Theorems.hex_71.hex_28.Thm_GroundTheory_Automorphic_Reduction_maxCompact_le_normOneGL
import Theorems.hex_d9.hex_7d.Thm_GroundTheory_Automorphic_Reduction_mem_normOneGL
import Theorems.hex_79.hex_ba.Thm_GroundTheory_Automorphic_Reduction_norm_det_diagUnits_posRealToUnits
import Theorems.hex_72.hex_fe.Thm_GroundTheory_Automorphic_Reduction_norm_det_infAt_of_mem_maxCompact
import Theorems.hex_e4.hex_d2.Thm_GroundTheory_Global_IdeleClassGroup_continuous_ideleModule
import Theorems.hex_90.hex_56.Thm_GroundTheory_Global_IdeleGroup_continuous_ideleModule


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open scoped NumberField.AdeleRing RestrictedProduct
open GroundTheory.Global GroundTheory.Global.IdeleGroup
open MeasureTheory
open scoped Pointwise ENNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.Reduction
theorem _root_.solution {ω : Set (AdelicGLn.AdelicGL K n)} (hω : IsCompact ω)
    (t : ℝ) (w : InfinitePlace K) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ g ∈ siegelSet n ω t,
      1 ≤ (ideleModule K (AdelicGLn.det K n g) : ℝ) →
        (ideleModule K (AdelicGLn.det K n g) : ℝ) ≤ Real.exp 1 →
          c₁ ≤ ‖(infAt w g : Matrix (Fin n) (Fin n) w.Completion).det‖ ∧
            ‖(infAt w g : Matrix (Fin n) (Fin n) w.Completion).det‖ ≤ c₂ := by
  obtain ⟨B₁, B₂, hB₁, hB₁₂, hB⟩ := exists_pos_bounds hω (f := fun b => (ideleModule K (AdelicGLn.det K n b) : ℝ))
    (continuous_subtype_val.comp (continuous_ideleModule.comp (AdelicGLn.continuous_det K n)))
    (fun b _ => (ideleModule K (AdelicGLn.det K n b)).2)
  obtain ⟨m, M, hm, hmM', hmM⟩ := exists_pos_bounds hω
    (f := fun b => ‖(infAt w b : Matrix (Fin n) (Fin n) w.Completion).det‖)
    ((continuous_normDet w).comp (continuous_infAt w))
    (fun b _ => (normDet w (infAt w b)).2)
  set d := Module.finrank ℚ K
  have hd0 : 0 < d := Module.finrank_pos
  set X₁ : ℝ := min 1 B₂⁻¹
  set X₂ : ℝ := max 1 (Real.exp 1 / B₁)
  have hB₂ : 0 < B₂ := hB₁.trans_le hB₁₂
  have hX₁ : 0 < X₁ := lt_min one_pos (inv_pos.2 hB₂)
  refine ⟨m * X₁, M * X₂, mul_pos hm hX₁, ?_⟩
  rintro _ ⟨b, hbω, _, ⟨r, hr, -, rfl⟩, k, hk, rfl⟩ h1 h2
  have hdet := det_mul_mul b (diagUnits n fun i => posIdele (K := K) (r i) (hr i)) k
  rw [ideleModule_det_diagUnits_posIdele r hr, mem_normOneGL.1 (maxCompact_le_normOneGL hk),
    mul_one] at hdet
  set X : ℝ := ∏ i, r i with hX
  have hXpos : 0 < X := Finset.prod_pos fun i _ => hr i
  have hb := hB b hbω
  have hXd1 : X ^ d ≤ Real.exp 1 / B₁ := by
    rw [le_div_iff₀ hB₁]
    calc X ^ d * B₁ ≤ X ^ d * (ideleModule K (AdelicGLn.det K n b) : ℝ) :=
          mul_le_mul_of_nonneg_left hb.1 (pow_nonneg hXpos.le _)
      _ = _ := by rw [mul_comm, ← hdet]
      _ ≤ Real.exp 1 := h2
  have hXd2 : B₂⁻¹ ≤ X ^ d := by
    rw [inv_le_iff_one_le_mul₀' hB₂]
    calc (1 : ℝ) ≤ _ := h1
      _ = (ideleModule K (AdelicGLn.det K n b) : ℝ) * X ^ d := hdet
      _ ≤ B₂ * X ^ d := mul_le_mul_of_nonneg_right hb.2 (pow_nonneg hXpos.le _)
  have hXlow : X₁ ≤ X := by
    rcases le_or_gt 1 X with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (hXd2.trans (pow_le_of_le_one hXpos.le h.le hd0.ne'))
  have hXup : X ≤ X₂ := by
    rcases le_or_gt X 1 with h | h
    · exact h.trans (le_max_left _ _)
    · exact (le_self_pow₀ h.le hd0.ne').trans (hXd1.trans (le_max_right _ _))
  have hloc : ‖(infAt w (b * diagUnits n (fun i => posIdele (K := K) (r i) (hr i)) * k) :
      Matrix (Fin n) (Fin n) w.Completion).det‖ =
      ‖(infAt w b : Matrix (Fin n) (Fin n) w.Completion).det‖ * X := by
    rw [infAt_mul, infAt_mul, Units.val_mul, Units.val_mul, det_mul, det_mul, norm_mul, norm_mul,
      infAt_diagUnits_posIdele w r hr, norm_det_diagUnits_posRealToUnits w r hr,
      norm_det_infAt_of_mem_maxCompact hk, mul_one]
  rw [hloc]
  have hbw := hmM b hbω
  exact ⟨mul_le_mul hbw.1 hXlow hX₁.le (hm.le.trans hbw.1),
    mul_le_mul hbw.2 hXup hXpos.le (hm.le.trans hmM')⟩
end GroundTheory.Automorphic.Reduction
