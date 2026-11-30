-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeMultiplicative_exists_form_of_mem_chartRingZ_05cf29541131
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:35:35.134985+00:00
-- url     : https://prove2.me/submissions/45f10145-d5e6-40a9-9566-d4323958b88e

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_c2.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEmbeddingWeight
import Definitions.hex_25.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwistIntersectionInt
import Definitions.hex_4a.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsUnitApprox
import Definitions.hex_80.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsConstantsRegular
import Definitions.hex_6a.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ExistsFormOfMemChartRingZ
import Theorems.hex_bd.hex_28.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeMultiplicative_mh_mul_69e0b314e16a
import Theorems.hex_ab.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeMultiplicative_mh_add_e3937d053a09
import Theorems.hex_8d.hex_36.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeMultiplicative_mh_C_f0edc937bf05
import Theorems.hex_7b.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeMultiplicative_mh_X_fd407a96c011
import Theorems.hex_c9.hex_46.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeMultiplicative_mh_coordProd_173f70985795
import Theorems.hex_59.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeMultiplicative_coordProd_add_52172f2767da
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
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
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Topology NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ArithmeticVolumeMultiplicative
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
open Classical
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ArithmeticVolumeMultiplicative
theorem _root_.solution {Ω : Type} [Field Ω] {y : (Σ k, ι k) → Ω} {c : ∀ k, ι k}
    (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) {s : Ω} (hs : s ∈ chartRingZ y c) :
    ∃ (d : K → ℕ) (G : MRing ι), IsMultiHomog G d ∧
      aeval y G = s * aeval y (∏ k, (X ⟨k, c k⟩ : MRing ι) ^ d k) := by
  classical
  unfold chartRingZ at hs
  induction hs using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨k, i⟩ := p
    refine ⟨Pi.single k 1, X ⟨k, i⟩, mh_X k i, ?_⟩
    have hm : aeval y (∏ k', (X ⟨k', c k'⟩ : MRing ι) ^ (Pi.single k 1 : K → ℕ) k') = y ⟨k, c k⟩ := by
      rw [map_prod, Finset.prod_eq_single k]
      · simp
      · intro b _ hb
        simp [Pi.single_eq_of_ne hb]
      · simp
    rw [hm, aeval_X, div_mul_cancel₀ _ (hc k)]
  | algebraMap r =>
    exact ⟨0, C r, mh_C r, by simp⟩
  | add s t _ _ hs ht =>
    obtain ⟨d1, G1, hG1, e1⟩ := hs
    obtain ⟨d2, G2, hG2, e2⟩ := ht
    refine ⟨d1 + d2, G1 * (∏ k, X ⟨k, c k⟩ ^ d2 k) + G2 * (∏ k, X ⟨k, c k⟩ ^ d1 k), ?_, ?_⟩
    · refine mh_add (mh_mul hG1 (mh_coordProd c d2)) ?_
      rw [add_comm d1 d2]
      exact mh_mul hG2 (mh_coordProd c d1)
    · rw [coordProd_add, map_add, map_mul, map_mul, map_mul, e1, e2]
      ring
  | mul s t _ _ hs ht =>
    obtain ⟨d1, G1, hG1, e1⟩ := hs
    obtain ⟨d2, G2, hG2, e2⟩ := ht
    refine ⟨d1 + d2, G1 * G2, mh_mul hG1 hG2, ?_⟩
    rw [coordProd_add, map_mul, map_mul, e1, e2]
    ring
end GroundTheory.Heights₂.Heights.HilbertSamuel.ArithmeticVolumeMultiplicative
