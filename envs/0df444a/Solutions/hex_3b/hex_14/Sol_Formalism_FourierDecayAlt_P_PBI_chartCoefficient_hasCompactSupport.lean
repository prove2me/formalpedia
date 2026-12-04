-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBI.chartCoefficient_hasCompactSupport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T19:06:06.71604+00:00
-- url     : https://prove2.me/submissions/33f3443a-e132-4c53-b849-843eddccd778

import Definitions.hex_6f.hex_11.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsOpenDetBottomLeftNeZero
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_d9.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixTranspose
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_ae.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChartCoefficientHasCompactSupport
import Theorems.hex_bf.hex_4c.Thm_Formalism_FourierDecayAlt_P_PBI_djU_psiC
import Theorems.hex_18.hex_78.Thm_Formalism_FourierDecayAlt_P_PBI_chart_psiC
import Theorems.hex_dc.hex_7e.Thm_Formalism_FourierDecayAlt_P_PBI_ms_psiC
import Theorems.hex_74.hex_0e.Thm_Formalism_FourierDecayAlt_P_PBI_continuousAt_of_ms
import Theorems.hex_6f.hex_38.Thm_P2M_Formalism_FourierDecayAlt_P_PBI_continuous_gN__6b27b0a86326
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_17.hex_fe.Thm_Formalism_FourierDecayAlt_P_B7_isClosed_GV
import Theorems.hex_14.hex_fc.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_mono
import Theorems.hex_84.hex_3d.Thm_Formalism_FourierDecayAlt_P_JCx1_contDiff_Gf
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_f1.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_smul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_35.hex_ec.Thm_Formalism_FourierDecayAlt_P_Mx8_z_mem
import Theorems.hex_e0.hex_20.Thm_Formalism_FourierDecayAlt_P_PBI_chart_contDiffOn
import Theorems.hex_bf.hex_51.Thm_Formalism_FourierDecayAlt_P_PBI_chart_spec
import Theorems.hex_c8.hex_36.Thm_Formalism_FourierDecayAlt_P_PBI_djU_ne_iff
import Theorems.hex_52.hex_5e.Thm_Formalism_FourierDecayAlt_P_PBI_isOpen_det_bottom_left_ne_zero
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_7d.hex_06.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_smul
import Theorems.hex_52.hex_04.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_smul
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_da.hex_db.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_smul
import Theorems.hex_46.hex_75.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_smul
import Theorems.hex_e7.hex_66.Thm_Formalism_FourierDecayAlt_P_Ux5_EB_mono
import Theorems.hex_47.hex_66.Thm_Formalism_FourierDecayAlt_P_level_function_slice
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U Formalism.FourierDecayAlt.P.Ux3
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI
open Formalism.FourierDecayAlt.P.PBI.Sm
variable {k j ρ : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)
namespace Formalism.FourierDecayAlt.P.PBI
theorem _root_.solution (Bs : B.RealPlaceData k (j + ρ) Wp Wq) (b b' : RC k j ρ → ℝ) (hb : ContDiff ℝ ∞ b)
    (hbc : HasCompactSupport b) (hb' : ContDiff ℝ ∞ b') (hb'c : HasCompactSupport b')
    (Φ : (Fin j → Fin j → ℂ) → Mt k ρ → (Wq →L[ℂ] Wp)) (V : Set ((Fin j → Fin j → ℂ) × Mt k ρ)) (hV : IsOpen V)
    (hΦ : ∀ q₀ ∈ V, Matrix.of q₀.2 ∈ B.GV k ρ → ∃ (U : Set ((Fin j → Fin j → ℂ) × Mt k ρ))
      (F : (Fin j → Fin j → ℂ) × Mt k ρ → (Wq →L[ℂ] Wp)), IsOpen U ∧ q₀ ∈ U ∧ ContDiffOn ℝ ∞ F U ∧
        ∀ q ∈ U, Matrix.of q.2 ∈ B.GV k ρ → Φ q.1 q.2 = F q)
    (K : Set ((Fin j → Fin j → ℂ) × Mt k ρ)) (hK : IsCompact K) (hKV : K ⊆ V)
    (hKpos : ∀ q ∈ K, (Matrix.of q.1).det ≠ 0 ∧
      0 < Gf k ρ (lowV k j ρ Bs.z) (lowV k j ρ Bs.z') (Matrix.of q.2))
    (hsupp : ∀ q, Matrix.of q.2 ∈ B.GV k ρ → q ∉ K → Φ q.1 q.2 = 0) :
    KB.CptCoef Bs (chartCoefficient b b' Φ) := by
  set KG : Set ((Fin j → Fin j → ℂ) × Mt k ρ) := K ∩ {q | Matrix.of q.2 ∈ B.GV k ρ} with hKG
  have hKGc : IsCompact KG := hK.inter_right (Formalism.FourierDecayAlt.P.B7.isClosed_GV.preimage continuous_snd)
  set C := psiC '' ((tsupport b ×ˢ tsupport b') ×ˢ KG) with hCdef
  have hCc : IsCompact C := by
    refine IsCompact.image_of_continuousOn ((hbc.isCompact.prod hb'c.isCompact).prod hKGc) fun q hq => ?_
    exact (continuousAt_of_ms (ms_psiC q (hKpos q.2 hq.2.1).1)).continuousWithinAt

  have hsub : ∀ g ∈ B.GV k (j + ρ), chartCoefficient b b' Φ g ≠ 0 → g ∈ C := by
    intro g hg hne
    have hD : DjU k j ρ g ≠ 0 := by
      intro h0; apply hne; unfold chartCoefficient; rw [if_neg (not_not.2 h0)]
    obtain ⟨hZ, hμ, heq⟩ := chart_spec g hg hD
    unfold chartCoefficient at hne
    rw [if_pos hD] at hne
    have hμ' : Matrix.of (chart (Matrix.of.symm g)).2.2 ∈ B.GV k ρ := by
      simpa [chart] using hμ
    obtain ⟨hc, hΦne⟩ := smul_ne_zero_iff.1 hne
    have hc' : b (chart (Matrix.of.symm g)).1.1 * b' (chart (Matrix.of.symm g)).1.2 ≠ 0 := by exact_mod_cast hc
    obtain ⟨hb1, hb2⟩ := mul_ne_zero_iff.1 hc'
    have hK' : (chart (Matrix.of.symm g)).2 ∈ K := by
      by_contra hn; exact hΦne (hsupp _ hμ' hn)
    refine ⟨chart (Matrix.of.symm g), ⟨⟨subset_tsupport _ hb1, subset_tsupport _ hb2⟩, hK', hμ'⟩, ?_⟩
    unfold psiC chart
    simp only [Equiv.apply_symm_apply]
    exact heq.symm
  refine ⟨?_, ?_, ?_⟩
  ·
    intro g₀ hg₀
    by_cases hC : g₀ ∈ C
    · obtain ⟨q₁, hq₁, rfl⟩ := hC
      have hdet : (Matrix.of q₁.2.1).det ≠ 0 := (hKpos _ hq₁.2.1).1
      have hμ₁ : Matrix.of q₁.2.2 ∈ B.GV k ρ := hq₁.2.2
      have hch₁ := chart_psiC hdet hμ₁
      obtain ⟨UΦ, FΦ, hUΦ, hq₁U, hFΦ, hΦF⟩ := hΦ q₁.2 (hKV hq₁.2.1) hμ₁
      have hOpenD : IsOpen {g : B.Mat k (j + ρ) | (bk31 g).det ≠ 0} := isOpen_det_bottom_left_ne_zero
      have hchc : ContDiffOn ℝ ∞' (fun g : B.Mat k (j + ρ) => chart (Matrix.of.symm g))
          {g : B.Mat k (j + ρ) | (bk31 g).det ≠ 0} := chart_contDiffOn
      set U := {g : B.Mat k (j + ρ) | (bk31 g).det ≠ 0} ∩
        (fun g : B.Mat k (j + ρ) => (chart (Matrix.of.symm g)).2) ⁻¹' UΦ with hUdef
      have hUo : IsOpen U :=
        (hchc.continuousOn.snd).isOpen_inter_preimage hOpenD hUΦ
      have hD₁ : (bk31 (psiC q₁)).det ≠ 0 := (djU_ne_iff _).1 (by rw [djU_psiC]; exact hdet)
      refine ⟨U, fun g => ((b (chart (Matrix.of.symm g)).1.1 * b' (chart (Matrix.of.symm g)).1.2 : ℝ) : ℂ) •
        FΦ (chart (Matrix.of.symm g)).2, hUo, ⟨hD₁, by simp only [Set.mem_preimage, hch₁]; exact hq₁U⟩, ?_, ?_⟩
      · have hsub' : U ⊆ {g : B.Mat k (j + ρ) | (bk31 g).det ≠ 0} := Set.inter_subset_left
        have hchU := hchc.mono hsub'
        have hx : ContDiffOn ℝ ∞' (fun g : B.Mat k (j + ρ) => b (chart (Matrix.of.symm g)).1.1) U :=
          hb.comp_contDiffOn ((contDiff_fst.comp contDiff_fst).comp_contDiffOn hchU)
        have hx' : ContDiffOn ℝ ∞' (fun g : B.Mat k (j + ρ) => b' (chart (Matrix.of.symm g)).1.2) U :=
          hb'.comp_contDiffOn ((contDiff_snd.comp contDiff_fst).comp_contDiffOn hchU)
        have hF : ContDiffOn ℝ ∞' (fun g : B.Mat k (j + ρ) => FΦ (chart (Matrix.of.symm g)).2) U :=
          hFΦ.comp (contDiff_snd.comp_contDiffOn hchU) (fun g hg => hg.2)
        have hc : ContDiffOn ℝ ∞' (fun g : B.Mat k (j + ρ) =>
            ((b (chart (Matrix.of.symm g)).1.1 * b' (chart (Matrix.of.symm g)).1.2 : ℝ) : ℂ)) U :=
          Complex.ofRealCLM.contDiff.comp_contDiffOn (hx.mul hx')
        exact hc.smul hF
      · intro g hgU hgG
        have hD : DjU k j ρ g ≠ 0 := (djU_ne_iff g).2 hgU.1
        obtain ⟨-, hμ, -⟩ := chart_spec g hgG hD
        have hμ' : Matrix.of (chart (Matrix.of.symm g)).2.2 ∈ B.GV k ρ := by simpa [chart] using hμ
        unfold chartCoefficient
        rw [if_pos hD, hΦF _ hgU.2 hμ']
    · refine ⟨Cᶜ, fun _ => 0, hCc.isClosed.isOpen_compl, hC, contDiffOn_const, fun g hgU hgG => ?_⟩
      by_contra hne
      exact hgU (hsub g hgG hne)
  · obtain ⟨R, hR⟩ := hCc.bddAbove_image continuous_gN'.continuousOn
    exact ⟨R, fun g hg hne => hR ⟨g, hsub g hg hne, rfl⟩⟩
  · by_cases hKe : KG.Nonempty
    · set hf : (Fin j → Fin j → ℂ) × Mt k ρ → ℝ := fun q =>
        Complex.normSq (Matrix.of q.1).det * Gf k ρ (lowV k j ρ Bs.z) (lowV k j ρ Bs.z') (Matrix.of q.2) with hfdef
      have hcont : Continuous hf := by
        have c1 : Continuous (fun q : (Fin j → Fin j → ℂ) × Mt k ρ => (Matrix.of q.1).det) :=
          Continuous.matrix_det continuous_fst
        have c2 : Continuous (fun q : (Fin j → Fin j → ℂ) × Mt k ρ =>
            Gf k ρ (lowV k j ρ Bs.z) (lowV k j ρ Bs.z') (Matrix.of q.2)) :=
          (Formalism.FourierDecayAlt.P.JCx1.contDiff_Gf (k := k) (r := ρ) _ _).continuous.comp continuous_snd
        exact (Complex.continuous_normSq.comp c1).mul c2
      obtain ⟨q₀, hq₀, hmin⟩ := hKGc.exists_isMinOn hKe hcont.continuousOn
      have hpos : 0 < hf q₀ := by
        obtain ⟨h1, h2⟩ := hKpos q₀ hq₀.1
        exact mul_pos (Complex.normSq_pos.2 h1) h2
      refine ⟨hf q₀, hpos, fun g hg hne => ?_⟩
      obtain ⟨q, hq, rfl⟩ := hsub g hg hne
      have e := level_function_slice k j ρ Bs.z Bs.z' Bs.z_mem Bs.z'_mem q.1.1 q.1.2 (Matrix.of q.2.1) (Matrix.of q.2.2)
      unfold psiC
      rw [e]
      exact hmin hq.2
    · refine ⟨1, one_pos, fun g hg hne => ?_⟩
      obtain ⟨q, hq, -⟩ := hsub g hg hne
      exact absurd ⟨q.2, hq.2⟩ hKe
end Formalism.FourierDecayAlt.P.PBI
