-- Prove2me | solution 1 for PositivityTheory.KB.SmoothPartitionUnityBasic.pf_TransZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:23:14.358116+00:00
-- url     : https://prove2.me/submissions/ae27e3e8-c2a9-494c-83a9-94bf765e4b25

import Definitions.hex_80.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_Smoothing
import Definitions.hex_10.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_MzMulEqOne
import Definitions.hex_21.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Gramlow
import Definitions.hex_32.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_TransZ
import Theorems.hex_fa.hex_13.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_TZ_core
import Theorems.hex_b8.hex_8b.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_TZ_reidx
import Theorems.hex_cb.hex_f9.Thm_UpperTheory_V_KT_gramlow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Matrix
namespace PositivityTheory.KB.SmoothPartitionUnityBasic
private theorem isHermitian_real_smul_add_real_smul {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (l : ℝ) (hl : 0 < l)
    (h : ∀ c : Fin n → ℤ, c ≠ 0 → l ≤ TZ.cz c ⬝ᵥ G *ᵥ TZ.cz c) :
    l ^ n ≤ (4 * (n : ℝ)) ^ n * G.det := by
  have h1 := UpperTheory.V.KT.gramlow (Fin n) (l⁻¹ • G) (hG.smul (inv_pos.2 hl)) (fun c hc => by
    have hc' := h c hc
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, le_inv_mul_iff₀ hl, mul_one]
    exact hc')
  rw [Matrix.det_smul, Fintype.card_fin, inv_pow] at h1
  have hln : 0 < l ^ n := pow_pos hl n
  calc l ^ n = l ^ n * 1 := (mul_one _).symm
    _ ≤ l ^ n * ((4 * (n : ℝ)) ^ n * ((l ^ n)⁻¹ * G.det)) := mul_le_mul_of_nonneg_left h1 hln.le
    _ = (4 * (n : ℝ)) ^ n * G.det := by field_simp
private theorem v_sub_one_add_le_v_pow_l_sub_one (n : ℕ) (G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hG : G.PosDef)
    (δ : ℝ) (hδ : 0 < δ) (hD : TZ.Dual G δ) :
    ∃ v : Fin (n + 1) → ℤ, v ≠ 0 ∧
      TZ.cz v ⬝ᵥ G *ᵥ TZ.cz v ≤ 2 * (4 * ((n : ℝ) + 1)) ^ 2 / δ := by
  by_contra hne
  push_neg at hne
  have hdet := hG.det_pos
  have ha : 0 < 4 * ((n : ℝ) + 1) := by positivity
  have h1 := isHermitian_real_smul_add_real_smul G hG (2 * (4 * ((n : ℝ) + 1)) ^ 2 / δ) (by positivity)
    (fun c hc => (hne c hc).le)
  have h2 := isHermitian_real_smul_add_real_smul G⁻¹ hG.inv δ hδ hD
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv'] at h2
  push_cast at h1 h2
  have key := mul_le_mul h1 h2 (by positivity) (by positivity)
  rw [← mul_pow, div_mul_cancel₀ _ hδ.ne'] at key
  have e : (4 * ((n : ℝ) + 1)) ^ (n + 1) * G.det * ((4 * ((n : ℝ) + 1)) ^ (n + 1) * (G.det)⁻¹)
      = ((4 * ((n : ℝ) + 1)) ^ 2) ^ (n + 1) := by
    calc _ = ((4 * ((n : ℝ) + 1)) ^ (n + 1)) ^ 2 * (G.det * (G.det)⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hdet.ne', mul_one, pow_right_comm]
  rw [e, mul_pow] at key
  have hX : 0 < ((4 * ((n : ℝ) + 1)) ^ 2) ^ (n + 1) := by positivity
  have h2p : (2 : ℝ) ≤ 2 ^ (n + 1) := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  nlinarith
end PositivityTheory.KB.SmoothPartitionUnityBasic
end

set_option autoImplicit false
open Matrix
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SmoothPartitionUnityBasic
namespace PositivityTheory.KB.SmoothPartitionUnityBasic
theorem _root_.solution : TransZ := by
  intro d
  obtain ⟨C, hC, h⟩ := TZ.core (fun n => 2 * (4 * ((n : ℝ) + 1)) ^ 2) (fun n => by positivity)
    (fun n G hG δ hδ hD => v_sub_one_add_le_v_pow_l_sub_one n G hG δ hδ hD) d
  exact ⟨C, hC, fun ι _ _ hι G hG δ hδ hD => TZ.reidx h ι hι G hG δ hδ hD⟩
end PositivityTheory.KB.SmoothPartitionUnityBasic
