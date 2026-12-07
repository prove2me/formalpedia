-- Prove2me | solution 2 for P2M_Formalism_FourierDecayAlt_P_CutBP_thmBpAt_of_leaves__c2613688e66b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:24:22.938146+00:00
-- url     : https://prove2.me/submissions/5d013d9b-535c-43a8-94af-74399bf9bc90

import Definitions.hex_eb.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutBP
import Definitions.hex_3e.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGerm
import Theorems.hex_69.hex_38.Thm_Formalism_FourierDecayAlt_P_CutBP_block_growth_bound_of_positive_germ
import Theorems.hex_fc.hex_cd.Thm_Formalism_FourierDecayAlt_P_CutBP_cptCoef_cutF
import Theorems.hex_ff.hex_28.Thm_Formalism_FourierDecayAlt_P_CutBP_cptCoef_fpm_of
import Theorems.hex_5e.hex_bd.Thm_Formalism_FourierDecayAlt_P_CutBP_posAt_of_cpt
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_a0.hex_1f.Thm_Formalism_FourierDecayAlt_P_corSOfLemmaS_statement
import Theorems.hex_af.hex_fd.Thm_Formalism_FourierDecayAlt_P_degree_of_lift_pairing
import Theorems.hex_e3.hex_34.Thm_Formalism_FourierDecayAlt_P_degree_of_plane_wave
import Theorems.hex_09.hex_a3.Thm_Formalism_FourierDecayAlt_P_head_continuity_at_zero_of_compact_coefficients
import Theorems.hex_bd.hex_76.Thm_Formalism_FourierDecayAlt_P_head_top
import Theorems.hex_4f.hex_5c.Thm_Formalism_FourierDecayAlt_P_integral_four_at_place
import Theorems.hex_88.hex_f4.Thm_Formalism_FourierDecayAlt_P_integral_three_at_place
import Theorems.hex_c0.hex_36.Thm_Formalism_FourierDecayAlt_P_lemma_s_induction_base
import Theorems.hex_af.hex_e3.Thm_Formalism_FourierDecayAlt_P_lemma_s_induction_up
import Theorems.hex_ce.hex_17.Thm_Formalism_FourierDecayAlt_P_lemma_s_of_parts
import Theorems.hex_0e.hex_f3.Thm_Formalism_FourierDecayAlt_P_limit_zero_at_place
import Theorems.hex_a2.hex_95.Thm_Formalism_FourierDecayAlt_P_list_duality_level_group
import Theorems.hex_18.hex_9c.Thm_Formalism_FourierDecayAlt_P_norm_bound_at_place
import Theorems.hex_07.hex_d4.Thm_Formalism_FourierDecayAlt_P_pb_formPos
import Theorems.hex_b3.hex_8a.Thm_Formalism_FourierDecayAlt_P_point_bound_of_corollary_s
import Theorems.hex_a0.hex_07.Thm_Formalism_FourierDecayAlt_P_radial_head
import Theorems.hex_9f.hex_ec.Thm_Formalism_FourierDecayAlt_P_regularity_at_place
import Theorems.hex_61.hex_62.Thm_Formalism_FourierDecayAlt_P_standard_pairing_of_heads
import Theorems.hex_a6.hex_d1.Thm_Formalism_FourierDecayAlt_P_theorem_b_of_parts
import Theorems.hex_33.hex_a9.Thm_Formalism_FourierDecayAlt_P_vector_isomorphism_levels
import Theorems.hex_e0.hex_7f.Thm_Formalism_FourierDecayAlt_P_vector_truncation_at_place


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ComplexConjugate ENNReal
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutBP
theorem _root_.solution (hA : P5.ThmPActual) (C₃ CΛ C₀ Cκ : ℝ) (hC₃ : 0 ≤ C₃) (hCΛ : 0 ≤ CΛ)
    (hC₀ : 1 / 2 ≤ C₀) :
    ∃ C₄ : ℝ, ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
      [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (p : KB.Pl P Wp Wq)
      (f : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (Ap Am : B.Mat P.k P.r → (Wq →L[ℂ] Wq))
      (ApPt AmPt : C.LPt → (Wq →L[ℂ] Wq)) (b Λ κ₀ : ℝ) (n₀ p₀ : ℕ) (χ nn : ℝ → ℝ) (Y : Finset ℝ) (K N : ℕ)
      (Cb : ℝ),
      3 ≤ b → 1 ≤ Λ → Λ ≤ b ^ (CΛ * ((2 * P.r + 2 : ℕ) : ℝ)) → 0 < κ₀ →
      κ₀ ≤ b ^ (Cκ * ((2 * P.r + 2 : ℕ) : ℝ) ^ 2) → 1 ≤ TBB.Tq p →
      n₀ ≤ 30 * (P.r + 1) ^ 2 + 6 → (p₀ : ℝ) ≤ C₀ * (3 * ((P.r : ℝ) + 1)) + 1 →
      3 ≤ K → (P.r + 1) * K ≤ N → C6.IsCut0 χ → (∀ y, 0 < nn y) →
      KB.InDDplus2 P p.l0 p.T.base Cb p.Θ → KB.CptCoef p.T.base f →
      B.CkOn ⊤ (B.GV P.k P.r) Ap → B.CkOn ⊤ (B.GV P.k P.r) Am →
      Amaps p f Ap Am ApPt AmPt b n₀ → BigCellDerivativeExpansion p f b C₃ (2 * p₀ + n₀) →
      TBBx5.WaveGrid p nn Y Λ K N → TBBx5.LiftGrid p nn Y Λ K N →
      GermCutPD p nn χ (TBBx4.fpm p f Ap p₀) Y K N → GermCutPD p nn χ (TBBx4.fpm p f Am p₀) Y K N →
      LimE p nn χ (TBBx4.fpm p f Ap p₀) Y N → LimE p nn χ (TBBx4.fpm p f Am p₀) Y N →
      LemB p (TBBx4.fpm p f Ap p₀) κ₀ → LemB p (TBBx4.fpm p f Am p₀) κ₀ →
      TBB.ThmBpAt p f b C₄ n₀ p₀ := by
  obtain ⟨C₂, hC₂, hLS⟩ := Formalism.FourierDecayAlt.P.lemma_s_of_parts Formalism.FourierDecayAlt.P.lemma_s_induction_base
    Formalism.FourierDecayAlt.P.lemma_s_induction_up
  obtain ⟨C₄, hC₄⟩ := Formalism.FourierDecayAlt.P.theorem_b_of_parts C₃ CΛ C₀ C₂ Cκ hC₃ hCΛ hC₀ hC₂
  refine ⟨C₄, ?_⟩
  intro Wp Wq _ _ _ _ _ _ P p f Ap Am ApPt AmPt b Λ κ₀ n₀ p₀ χ nn Y K N Cb hb hΛ hΛb hκ hκb hT hn₀ hp₀ hK hKN hχ
    hnn hCb hf hfAp hfAm hAm hexp hWG hLG hGp hGm hEp hEm hBp hBm
  have hPS : KB.PStd := Formalism.FourierDecayAlt.P.standard_pairing_of_heads Formalism.FourierDecayAlt.P.radial_head Formalism.FourierDecayAlt.P.head_top
  have hPt : ∀ F : B.Mat P.k P.r → (Wq →L[ℂ] Wp), KB.CptCoef p.T.base F → GermCutPD p nn χ F Y K N →
      LimE p nn χ F Y N → LemB p F κ₀ → TBB.PtBound p F (κ₀ * (C₂ * Λ ^ 2) ^ (P.r + 1)) := by
    intro F hF hG hE hB
    refine Formalism.FourierDecayAlt.P.point_bound_of_corollary_s Wp Wq P p nn χ F Y Λ K N C₂ κ₀ hC₂.le hκ hnn
      ⟨1, one_pos, fun ε hε _ => ?_⟩ (Formalism.FourierDecayAlt.P.vector_truncation_at_place p χ F hχ.2.2)
      (Formalism.FourierDecayAlt.P.limit_zero_at_place p nn χ F Y N κ₀ hE hB)
    have hGc : KB.CptCoef p.T.base (D.cutF p.T.base χ F ε) := cptCoef_cutF p.T.base hχ hF ε
    have hPos : TBB.PosAt p nn (D.cutF p.T.base χ F ε) Y N :=
      posAt_of_cpt hA p nn _ Y N (fun y => (hnn y).le) hGc
    have hI2 := Formalism.FourierDecayAlt.P.head_continuity_at_zero_of_compact_coefficients hPS hA p nn _ Y N Cb hCb hGc
    have hI3 := Formalism.FourierDecayAlt.P.integral_three_at_place hA hPS Formalism.FourierDecayAlt.P.vector_isomorphism_levels Formalism.FourierDecayAlt.P.list_duality_level_group
      Formalism.FourierDecayAlt.P.degree_of_plane_wave (Formalism.FourierDecayAlt.P.pb_formPos : PBL.FormPos) p nn _ Y Λ K N Cb hCb hGc hnn hWG
    have hI4 := Formalism.FourierDecayAlt.P.integral_four_at_place hA Formalism.FourierDecayAlt.P.list_duality_level_group Formalism.FourierDecayAlt.P.degree_of_lift_pairing
      (Formalism.FourierDecayAlt.P.pb_formPos : PBL.FormPos) p nn _ Y Λ K N hGc hnn hLG
    have hI5 := block_growth_bound_of_positive_germ p nn _ Y K N hPos (hG ε hε)
    exact Formalism.FourierDecayAlt.P.corSOfLemmaS_statement Wp Wq P p nn _ Y Λ K N C₂ hKN hC₂.le hPos
      (hLS Wp Wq P p nn _ Y Λ K N hK hΛ hPos hI2 hI3 hI4 hI5)
  obtain ⟨h1, h2, h3, h4, h5⟩ := hAm
  have hNorm := Formalism.FourierDecayAlt.P.norm_bound_at_place p f Ap Am ApPt AmPt b n₀ p₀ h1 h2 h3 h4 h5
  have hReg := Formalism.FourierDecayAlt.P.regularity_at_place p f b C₃ (2 * p₀ + n₀) (by linarith) hexp
  exact hC₄ Wp Wq P p f _ _ b Λ κ₀ n₀ p₀ hb hΛ hΛb hκ hκb hT hn₀ hp₀ hNorm
    (hPt _ (cptCoef_fpm_of p p₀ hf hfAp) hGp hEp hBp) (hPt _ (cptCoef_fpm_of p p₀ hf hfAm) hGm hEm hBm) hReg
end Formalism.FourierDecayAlt.P.CutBP
