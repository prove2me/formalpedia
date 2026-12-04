-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx2.J0.adjR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:30:54.84716+00:00
-- url     : https://prove2.me/submissions/7ef93c87-8acb-443a-8976-ded544827f91

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_66.hex_8e.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_z_ne
import Theorems.hex_b1.hex_5c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_ev_zi
import Theorems.hex_72.hex_82.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_ev_zbi
import Theorems.hex_21.hex_02.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_th_gg
import Theorems.hex_d2.hex_a0.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_thb_gg
import Theorems.hex_ed.hex_a6.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_ibp
import Theorems.hex_22.hex_8e.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_inner_eq_integral_alt
import Theorems.hex_e5.hex_de.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_S_ext
import Theorems.hex_27.hex_87.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_eval_zeta
import Theorems.hex_5c.hex_8d.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_ev_zb
import Theorems.hex_dc.hex_8c.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_ev_gg
import Theorems.hex_72.hex_0c.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_z_ne
import Theorems.hex_b7.hex_4b.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_ev_zi
import Theorems.hex_cb.hex_58.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_ev_zbi
import Theorems.hex_b7.hex_ff.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_GR_le
import Theorems.hex_51.hex_42.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_th_gg
import Theorems.hex_19.hex_d2.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_thb_gg
import Theorems.hex_39.hex_14.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_th_cj
import Theorems.hex_83.hex_13.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_thb_cj
import Theorems.hex_e5.hex_1a.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_ibp
import Theorems.hex_10.hex_63.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_ev_aesm
import Theorems.hex_92.hex_f5.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_neg
import Theorems.hex_94.hex_dc.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_smul
import Theorems.hex_40.hex_08.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_integrable_mul_cj
import Theorems.hex_aa.hex_2b.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_ideleNorm_embedding_neg_one_real
import Theorems.hex_29.hex_b0.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_norm_gg
import Theorems.hex_b3.hex_cb.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_square_integrable_zetabar_of_zeta
import Theorems.hex_67.hex_15.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Bdd_neg
import Theorems.hex_dd.hex_c6.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_inner_eq_integral_alt
import Theorems.hex_c1.hex_c5.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_int_add
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_cf.hex_30.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_add
import Theorems.hex_b8.hex_ce.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_neg
import Theorems.hex_1f.hex_08.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPolyS_add
import Theorems.hex_26.hex_47.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_neg
import Theorems.hex_b0.hex_af.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_smul
import Theorems.hex_65.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_add
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_a4.hex_ae.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_sub
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_25.hex_62.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_neg
import Theorems.hex_f1.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_smul
import Theorems.hex_1d.hex_54.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sub
import Theorems.hex_0d.hex_25.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_add
import Theorems.hex_a9.hex_c2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_neg
import Theorems.hex_f7.hex_c0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx2 Formalism.FourierDecayAlt.P.MAx2.J0
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory Finset
open scoped ComplexConjugate
noncomputable section
variable {τ : ℝ}
namespace Formalism.FourierDecayAlt.P.MAx2.J0
theorem _root_.solution (hτ : 0 ≤ τ) {f g : S τ} {δ : ℝ} (hδ : 0 < δ)
    (h0 : ∀ q : Qp 0 τ, GR q ≤ δ → ev f q = 0)
    (f0 : L2 f) (f1 : L2 (z * f)) (f2 : L2 (gg * (zi * th f))) (f3 : L2 (gg * (zbi * thb f)))
    (g0 : L2 g) (g1 : L2 (z * g)) (g2 : L2 (gg * (zi * th g))) (g3 : L2 (gg * (zbi * thb g))) (c : ℂ) :
    ip0 (opR c f) g = ip0 f (opRs c g) ∧ ip0 (opV c f) g = ip0 f (opVs c g) := by
  have g1' : L2 (zb * g) := L2.square_integrable_zetabar_of_zeta g1
  have hz0 : ∀ q : Qp 0 τ, Complex.normSq q.1.2 - τ ≤ δ → ev (f * cj (gg * g)) q = 0 := fun q hq => by
    rw [ev_mul, h0 q hq, zero_mul]
  have b0 : Integrable (ev (f * cj (gg * g))) (mu0 0 τ) := by
    refine (L2.integrable_mul_cj f1 g1).norm.mono' (ev_aesm _) (Filter.Eventually.of_forall fun q => ?_)
    have e1 : ‖ev (f * cj (gg * g)) q‖ = GR q * (‖ev f q‖ * ‖ev g q‖) := by
      simp only [ev_mul, ev_cj, norm_mul, Complex.norm_conj, norm_gg]; ring
    have e2 : ‖ev ((z * f) * cj (z * g)) q‖ = ‖q.1.2‖ ^ 2 * (‖ev f q‖ * ‖ev g q‖) := by
      simp only [ev_mul, ev_cj, norm_mul, Complex.norm_conj, ideleNorm_embedding_neg_one_real]; ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right (GR_le hτ q) (by positivity)
  have i1 : zi * th (f * cj (gg * g)) = (gg * (zi * th f)) * cj g + f * cj (z * g + gg * (zbi * thb g)) := by
    rw [th_mul, th_cj, thb_mul, thb_gg hτ]
    refine S_ext fun q => ?_
    have := z_ne hτ q
    have h2 : conj q.1.2 ≠ 0 := (map_ne_zero _).2 this
    simp only [ev_mul, ev_add, ev_cj, ev_zi hτ, ev_zbi hτ, eval_zeta, ev_zb, ev_gg, map_mul, map_add, map_sub,
      Complex.conj_conj, Complex.conj_ofReal, map_inv₀]
    field_simp
    try ring
  have i2 : zbi * thb (f * cj (gg * g)) = (gg * (zbi * thb f)) * cj g + f * cj (zb * g + gg * (zi * th g)) := by
    rw [thb_mul, thb_cj, th_mul, th_gg hτ]
    refine S_ext fun q => ?_
    have := z_ne hτ q
    have h2 : conj q.1.2 ≠ 0 := (map_ne_zero _).2 this
    simp only [ev_mul, ev_add, ev_cj, ev_zi hτ, ev_zbi hτ, eval_zeta, ev_zb, ev_gg, map_mul, map_add, map_sub,
      Complex.conj_conj, Complex.conj_ofReal, map_inv₀]
    field_simp
    try ring
  have a1 : Integrable (ev (zi * th (f * cj (gg * g)))) (mu0 0 τ) := by
    rw [i1]; exact int_add (L2.integrable_mul_cj f2 g0) (L2.integrable_mul_cj f0 (g1.add g3))
  have a2 : Integrable (ev (zbi * thb (f * cj (gg * g)))) (mu0 0 τ) := by
    rw [i2]; exact int_add (L2.integrable_mul_cj f3 g0) (L2.integrable_mul_cj f0 (g1'.add g2))
  obtain ⟨j1, j2⟩ := ibp hτ hδ hz0 b0 a1 a2
  have hs : ∀ c : ℂ, opRs c g = (z * g + gg * (zbi * thb g)) - conj c • (z * g) := fun c => by
    unfold opRs
    rw [thb_mul, thb_gg hτ]
    refine S_ext fun q => ?_
    have := z_ne hτ q
    have h2 : conj q.1.2 ≠ 0 := (map_ne_zero _).2 this
    simp only [ev_mul, ev_add, ev_sub, ev_smul, ev_zbi hτ, eval_zeta, ev_zb]
    field_simp
  have hvs : ∀ c : ℂ, opVs c g = -(zb * g + gg * (zi * th g)) - conj c • (zb * g) := fun c => by
    unfold opVs
    rw [th_mul, th_gg hτ]
    refine S_ext fun q => ?_
    have := z_ne hτ q
    simp only [ev_mul, ev_add, ev_sub, ev_neg, ev_smul, ev_zi hτ, eval_zeta, ev_zb]
    field_simp
  constructor
  · have e : ∀ q, ev (opR c f * cj g) q = ev (f * cj (opRs c g)) q - ev (zi * th (f * cj (gg * g))) q := fun q => by
      rw [i1, hs]
      have := z_ne hτ q
      have h2 : conj q.1.2 ≠ 0 := (map_ne_zero _).2 this
      simp only [opR, ev_mul, ev_add, ev_sub, ev_neg, ev_smul, ev_cj, ev_zi hτ, ev_zbi hτ, eval_zeta, ev_zb, ev_gg, map_mul,
        map_add, map_sub, map_neg, Complex.conj_conj, Complex.conj_ofReal, map_inv₀]
      field_simp
      try ring
    have r1 : Integrable (ev (f * cj (opRs c g))) (mu0 0 τ) := by
      rw [hs]; exact L2.integrable_mul_cj f0 ((g1.add g3).sub (g1.smul _))
    rw [inner_eq_integral_alt, inner_eq_integral_alt]
    simp only [e]
    rw [integral_sub r1 a1, j1, sub_zero]
  · have e : ∀ q, ev (opV c f * cj g) q = ev (f * cj (opVs c g)) q + ev (zbi * thb (f * cj (gg * g))) q := fun q => by
      rw [i2, hvs]
      have := z_ne hτ q
      have h2 : conj q.1.2 ≠ 0 := (map_ne_zero _).2 this
      simp only [opV, ev_mul, ev_add, ev_sub, ev_neg, ev_smul, ev_cj, ev_zi hτ, ev_zbi hτ, eval_zeta, ev_zb, ev_gg, map_mul,
        map_add, map_sub, map_neg, Complex.conj_conj, Complex.conj_ofReal, map_inv₀]
      field_simp
      try ring
    have r2 : Integrable (ev (f * cj (opVs c g))) (mu0 0 τ) := by
      rw [hvs]; exact L2.integrable_mul_cj f0 ((g1'.add g2).neg.sub (g1'.smul _))
    rw [inner_eq_integral_alt, inner_eq_integral_alt]
    simp only [e]
    rw [integral_add r2 a2, j2, add_zero]
end Formalism.FourierDecayAlt.P.MAx2.J0
