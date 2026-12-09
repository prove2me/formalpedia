-- Prove2me | solution 1 for GlobalTheory.EisMidHt.midSet_sum_rpow_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T17:39:19.693874+00:00
-- url     : https://prove2.me/submissions/6c16331c-b492-4bf4-811b-531be3561cd6

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_2c.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightFirstColumnPositiveStatement
import Definitions.hex_ce.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinHeightSmulInvariantStatement
import Definitions.hex_2d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinLineRepsExistStatement
import Definitions.hex_c2.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinHeightLowerBoundStatement
import Definitions.hex_44.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinLineRepsSumStatement
import Definitions.hex_1d.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinSeriesConvergesRightHalf
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_e7.hex_b1.Thm_GlobalTheory_T_eisenstein_height_lower_bound
import Theorems.hex_37.hex_35.Thm_GlobalTheory_T_eisenstein_height_smul_invariant
import Theorems.hex_d2.hex_4c.Thm_GlobalTheory_T_eisenstein_line_reps_exist
import Theorems.hex_78.hex_83.Thm_GlobalTheory_T_eisenstein_line_reps_sum
import Theorems.hex_a1.hex_06.Thm_GlobalTheory_T_height_first_column_positive
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.EisMidHt
namespace GlobalTheory.EisMidHt
theorem _root_.solution : GlobalTheory.Published.EisensteinIsotropicLine → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ)
    (J : Matrix (Fin n) (Fin n) E) (r : ℕ) (X Y : Matrix (Fin n) (Fin (r + 1)) E) (L : Submodule (𝓞 E) (Fin n → E))
    (a : GL (Fin n) (AF F ⊗[F] E)) (h : GAd σ J → ℝ), HidaSetting σ J X Y L a h →
    ∀ T, GlobalTheory.EisCT.IsTransv σ J (col0 X) T → ∀ s : ℝ, (n : ℝ) - 2 < s →
      ∑' t : GlobalTheory.EisCT.midSet σ J (col0 X) T, ENNReal.ofReal (h t.1.1 ^ s) < ⊤ := by
  intro hP F E _ _ _ _ _ σ n J r X Y L a h hS T hT s hs
  have hn : (4 : ℝ) ≤ n := by exact_mod_cast hS.2.2.2.1
  obtain ⟨hpos, hid⟩ := GlobalTheory.T.height_first_column_positive F E σ n J r X Y L a h hS
  obtain ⟨Yr, hY, f, hf, hfe⟩ := GlobalTheory.T.eisenstein_line_reps_exist F E σ n J r X Y L a h hS T hT
  obtain ⟨C, hC⟩ := GlobalTheory.T.eisenstein_height_lower_bound F E σ n J r X Y L a h hS s (by linarith)
  have hD := GlobalTheory.T.eisenstein_line_reps_sum hP F E σ n J r X Y L a h hS Yr hY (s - 1) (by linarith)
  have hnn : ∀ u, 0 ≤ GlobalTheory.EisMidHt.ht L a u := fun u =>
    mul_nonneg (finprod_nonneg fun _ => NNReal.coe_nonneg _)
      (Finset.prod_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _)
  let Q : Yr → E → ENNReal := fun y c => ENNReal.ofReal (GlobalTheory.EisMidHt.ht L a (GlobalTheory.EisMidHt.adVec F (y.1 + c • GlobalTheory.EisMidHt.firstColumn X)) ^ (-s))
  have hterm : ∀ t : GlobalTheory.EisCT.midSet σ J (col0 X) T,
      ENNReal.ofReal (h t.1.1 ^ s) = ENNReal.ofReal (GlobalTheory.EisMidHt.ht L a (GlobalTheory.EisMidHt.adVec F (GlobalTheory.EisMidHt.firstColumn X)) ^ s) * Q (f t).1 (f t).2 := by
    intro t
    obtain ⟨μ, hμ, he⟩ := hfe t
    have h1 := hid t.1.1
    rw [he, GlobalTheory.T.eisenstein_height_smul_invariant F E σ n J r X Y L a h hS μ hμ] at h1
    generalize hzdef : GlobalTheory.EisMidHt.ht L a (GlobalTheory.EisMidHt.adVec F ((f t).1.1 + (f t).2 • GlobalTheory.EisMidHt.firstColumn X)) = z at h1 ⊢
    have hz0 : 0 ≤ z := hzdef ▸ hnn _
    have hz : 0 < z := by
      rcases hz0.lt_or_eq with hz | hz
      · exact hz
      · rw [← hz, mul_zero] at h1; linarith
    have hht : h t.1.1 = GlobalTheory.EisMidHt.ht L a (GlobalTheory.EisMidHt.adVec F (GlobalTheory.EisMidHt.firstColumn X)) / z := by
      rw [eq_div_iff hz.ne']; exact h1
    rw [hht, Real.div_rpow hpos.le hz0, div_eq_mul_inv, ← Real.rpow_neg hz0,
      ENNReal.ofReal_mul (Real.rpow_nonneg hpos.le _)]
    subst hzdef; rfl
  calc ∑' t : GlobalTheory.EisCT.midSet σ J (col0 X) T, ENNReal.ofReal (h t.1.1 ^ s)
      = ∑' t : GlobalTheory.EisCT.midSet σ J (col0 X) T,
          ENNReal.ofReal (GlobalTheory.EisMidHt.ht L a (GlobalTheory.EisMidHt.adVec F (GlobalTheory.EisMidHt.firstColumn X)) ^ s) * Q (f t).1 (f t).2 := tsum_congr hterm
    _ = ENNReal.ofReal (GlobalTheory.EisMidHt.ht L a (GlobalTheory.EisMidHt.adVec F (GlobalTheory.EisMidHt.firstColumn X)) ^ s) *
          ∑' t : GlobalTheory.EisCT.midSet σ J (col0 X) T, (fun p : Yr × E => Q p.1 p.2) (f t) := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (GlobalTheory.EisMidHt.ht L a (GlobalTheory.EisMidHt.adVec F (GlobalTheory.EisMidHt.firstColumn X)) ^ s) * ∑' p : Yr × E, Q p.1 p.2 :=
          by gcongr; exact ENNReal.tsum_comp_le_tsum_of_injective hf _
    _ = ENNReal.ofReal (GlobalTheory.EisMidHt.ht L a (GlobalTheory.EisMidHt.adVec F (GlobalTheory.EisMidHt.firstColumn X)) ^ s) * ∑' y : Yr, ∑' c : E, Q y c := by rw [ENNReal.tsum_prod]
    _ ≤ ENNReal.ofReal (GlobalTheory.EisMidHt.ht L a (GlobalTheory.EisMidHt.adVec F (GlobalTheory.EisMidHt.firstColumn X)) ^ s) *
          ∑' y : Yr, ENNReal.ofReal C * ENNReal.ofReal (GlobalTheory.EisMidHt.ht L a (GlobalTheory.EisMidHt.adVec F y.1) ^ (1 - s)) := by
          gcongr with y
          obtain ⟨h0, -, h1, h2⟩ := hY.1 y.1 y.2
          exact hC y.1 h0 h1 h2
    _ = ENNReal.ofReal (GlobalTheory.EisMidHt.ht L a (GlobalTheory.EisMidHt.adVec F (GlobalTheory.EisMidHt.firstColumn X)) ^ s) *
          (ENNReal.ofReal C * ∑' y : Yr, ENNReal.ofReal (GlobalTheory.EisMidHt.ht L a (GlobalTheory.EisMidHt.adVec F y.1) ^ (1 - s))) := by
          rw [ENNReal.tsum_mul_left]
    _ < ⊤ := by
          refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
          have e : (1 - s) = -(s - 1) := by ring
          rw [e]; exact hD
end GlobalTheory.EisMidHt
