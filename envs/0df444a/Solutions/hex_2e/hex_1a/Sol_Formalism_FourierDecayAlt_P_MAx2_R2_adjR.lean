-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx2.R2.adjR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:29:23.719156+00:00
-- url     : https://prove2.me/submissions/561ef4a9-5277-48c0-aea6-9a83717df4c3

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_b1.hex_5c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_ev_zi
import Theorems.hex_72.hex_82.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_ev_zbi
import Theorems.hex_4c.hex_b4.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Bd_mono
import Theorems.hex_89.hex_27.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_bd_zi
import Theorems.hex_21.hex_16.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_bd_zbi
import Theorems.hex_fc.hex_04.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_integrable_ev
import Theorems.hex_ed.hex_a6.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_ibp
import Theorems.hex_40.hex_75.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_bd
import Theorems.hex_ae.hex_fc.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_mono
import Theorems.hex_3b.hex_65.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_t1
import Theorems.hex_58.hex_a8.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_first_order_gamma
import Theorems.hex_22.hex_8e.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_inner_eq_integral_alt
import Theorems.hex_50.hex_1b.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_cj_mul
import Theorems.hex_15.hex_63.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_cj_gg
import Theorems.hex_f8.hex_5f.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_mul
import Theorems.hex_a3.hex_4e.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_mul
import Theorems.hex_a3.hex_a6.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_mul
import Theorems.hex_bb.hex_3b.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_mul
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_4d.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_4f.hex_f2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_mul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_be.hex_ea.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_mul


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx2 Formalism.FourierDecayAlt.P.MAx2.R2
open Formalism.FourierDecayAlt.MA
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable {τ : ℝ}
namespace Formalism.FourierDecayAlt.P.MAx2.R2
theorem _root_.solution (hτ : 1 ≤ τ) {K K' : ℤ} {f g : S τ} {ε : ℝ} (hε : 0 < ε)
    (h0 : ∀ q : Qp 0 τ, Complex.normSq q.1.2 - τ ≤ ε → ev f q = 0) (hf : T1 K f) (hg : Cl K' g)
    (hK : K + K' + 2 ≤ -3) (c : ℂ) : ip0 (opR c f) g = ip0 f (opRs c g) ∧ ip0 (opV c f) g = ip0 f (opVs c g) := by
  have hh : T1 (K + (2 + K')) (f * cj (gg * g)) := by
    rw [cj_mul, cj_gg]; exact hf.mul hτ ((first_order_gamma hτ).mul hτ (hg.t1 hτ).cj)
  obtain ⟨i1, i2⟩ := ibp hτ hε (h := f * cj (gg * g)) (fun q hq => by rw [ev_mul, h0 q hq, zero_mul])
    (hh.1.mono hτ (by omega)) (hh.2.1.mono hτ (by omega)) (hh.2.2.mono hτ (by omega))
  have j1 := integrable_ev hτ ((((bd_zi hτ).mul hτ hh.2.1)).mono hτ (by omega))
  have j2 := integrable_ev hτ ((((bd_zbi hτ).mul hτ hh.2.2)).mono hτ (by omega))
  have r1 := integrable_ev hτ ((hf.1.mul hτ ((hg.opRs hτ c).bd hτ).cj).mono hτ (K' := -3) (by omega))
  have r2 := integrable_ev hτ ((hf.1.mul hτ ((hg.opVs hτ c).bd hτ).cj).mono hτ (K' := -3) (by omega))
  constructor
  · have e : ∀ q, ev (opR c f * cj g) q = ev (f * cj (opRs c g)) q - ev (zi * th (f * cj (gg * g))) q := fun q => by
      rw [th_mul, th_cj]
      simp [opR, opRs, ev_zi hτ, ev_zbi hτ, eval_zeta, ev_zb, ev_gg]
      ring
    rw [inner_eq_integral_alt, inner_eq_integral_alt]; simp only [e]
    rw [integral_sub r1 j1, i1, sub_zero]
  · have e : ∀ q, ev (opV c f * cj g) q = ev (f * cj (opVs c g)) q + ev (zbi * thb (f * cj (gg * g))) q := fun q => by
      rw [thb_mul, thb_cj]
      simp [opV, opVs, ev_zi hτ, ev_zbi hτ, eval_zeta, ev_zb, ev_gg]
      ring
    rw [inner_eq_integral_alt, inner_eq_integral_alt]; simp only [e]
    rw [integral_add r2 j2, i2, add_zero]
end Formalism.FourierDecayAlt.P.MAx2.R2
