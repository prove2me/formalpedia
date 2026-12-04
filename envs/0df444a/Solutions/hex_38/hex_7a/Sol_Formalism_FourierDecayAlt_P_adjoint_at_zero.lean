-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.adjoint_at_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T12:10:20.566558+00:00
-- url     : https://prove2.me/submissions/63b92964-0023-4a6e-b099-a038b1e9d442

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_2e.hex_1a.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_adjR
import Theorems.hex_e0.hex_20.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_act_mul
import Theorems.hex_98.hex_ef.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_act_one
import Theorems.hex_0d.hex_4d.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Ahat0
import Theorems.hex_7b.hex_76.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Ahatv0
import Theorems.hex_ee.hex_81.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_raising_action
import Theorems.hex_ab.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_raising_variant_action
import Theorems.hex_f5.hex_01.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_raising_star_action
import Theorems.hex_55.hex_92.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_R0vs_act
import Theorems.hex_1b.hex_91.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_act_mul
import Theorems.hex_fc.hex_34.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_act_one
import Theorems.hex_5d.hex_49.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Ahat0
import Theorems.hex_e2.hex_11.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Ahatv0
import Theorems.hex_d1.hex_e1.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_raising_action
import Theorems.hex_26.hex_9d.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_raising_variant_action
import Theorems.hex_b9.hex_05.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_raising_star_action
import Theorems.hex_2e.hex_96.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_R0vs_act
import Theorems.hex_94.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_van_phi
import Theorems.hex_03.hex_4f.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_adjR
import Theorems.hex_41.hex_70.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_square_integrable_words
import Theorems.hex_f3.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_mulmat_closure
import Theorems.hex_84.hex_d1.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_F_facts
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx2.J0
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.MA.JAdjZero := by
  intro P L j m hr hτ hL hD
  obtain ⟨k, r, T, T', uu, uu'⟩ := P
  simp only at hr
  subst hr
  intro φ ε hε hφ h0 hb β hβ X hX v w hl ha
  have hG : ∀ q, Gq (Pz k T T' uu uu') q = GR q := fun q => by simp [Gq, GR]
  have hφS : toSm (Pz k T T' uu uu') (fun q => (φ (Gq (Pz k T T' uu uu') q) : ℂ)) = phiS hφ := by
    simp only [hG]
    exact dif_pos (phi_smooth hφ)
  rw [hφS]
  have hδ : (0 : ℝ) < ε / 2 := by positivity
  obtain ⟨v0, v1, v2⟩ := van_phi hτ hφ hε h0 hb
  have hbm : MulMat (ε / 2) β := mulmat_closure hL hτ hδ hβ
  have hv := square_integrable_words hL hτ hD v (fun a h => ha a (List.mem_append_left _ h)) (show v.length + 1 ≤ m by omega)
  have hw := square_integrable_words hL hτ hD w (fun a h => ha a (List.mem_append_right _ h)) (show w.length + 1 ≤ m by omega)
  have hF := fun π => F_facts hτ v0 v1 v2 hbm hv π
  rw [act_mul _ β v.prod, act_mul _ (star X) w.prod]
  unfold ipA
  rcases hX with ((⟨y, rfl⟩ | ⟨y, rfl⟩) | ⟨y, rfl⟩) | ⟨y, rfl⟩
  · rw [Ahat0 L y, star_one, act_one, act_one]
  · refine Finset.sum_congr rfl fun π _ => ?_
    rw [raising_action hL hτ, raising_star_action hL hτ]
    obtain ⟨f0v, f0, f1, f2, f3⟩ := hF π
    obtain ⟨g0, g1, g2, g3⟩ := hw π
    exact (adjR hτ hδ f0v f0 f1 f2 f3 g0 g1 g2 g3 _).1
  · rw [Ahatv0 L y, star_one, act_one, act_one]
  · refine Finset.sum_congr rfl fun π _ => ?_
    rw [raising_variant_action hL hτ, R0vs_act hL hτ]
    obtain ⟨f0v, f0, f1, f2, f3⟩ := hF π
    obtain ⟨g0, g1, g2, g3⟩ := hw π
    exact (adjR hτ hδ f0v f0 f1 f2 f3 g0 g1 g2 g3 _).2
end Formalism.FourierDecayAlt.P
