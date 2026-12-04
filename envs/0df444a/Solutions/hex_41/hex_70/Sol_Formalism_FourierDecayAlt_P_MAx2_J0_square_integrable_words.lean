-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx2.J0.square_integrable_words
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:32:22.338917+00:00
-- url     : https://prove2.me/submissions/04490553-f92e-44e2-8df8-ced60c4ab985

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_e0.hex_20.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_act_mul
import Theorems.hex_ee.hex_81.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_raising_action
import Theorems.hex_ab.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_raising_variant_action
import Theorems.hex_10.hex_63.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_ev_aesm
import Theorems.hex_92.hex_f5.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_neg
import Theorems.hex_1b.hex_91.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_act_mul
import Theorems.hex_d1.hex_e1.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_raising_action
import Theorems.hex_26.hex_9d.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_raising_variant_action
import Theorems.hex_67.hex_15.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Bdd_neg
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b8.hex_ce.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_neg
import Theorems.hex_26.hex_47.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_neg
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_a4.hex_ae.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_sub
import Theorems.hex_25.hex_62.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_neg
import Theorems.hex_1d.hex_54.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sub
import Theorems.hex_a9.hex_c2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_neg
import Theorems.hex_f7.hex_c0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sub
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx2 Formalism.FourierDecayAlt.P.MAx2.J0
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory Finset
open scoped ComplexConjugate
noncomputable section
variable {τ : ℝ}
variable {k : ℕ} {T T' : ℝ} {uu uu' : ℕ → ℝ}
local notation "PP" => Pz k T T' uu uu'
namespace Formalism.FourierDecayAlt.P.MAx2.J0
theorem _root_.solution {L : LevelData (A PP (DQ PP)) 0} (hL : IsModelLevel PP (DQ PP) L) (hτ : 0 ≤ (PP).TT)
    {j : M.Ty PP → SmQ (PP).r (PP).TT} {m : ℕ} (hD : JDecay PP L j m) (w : List (A PP (DQ PP)))
    (hw : ∀ a ∈ w, a ∈ hatSet PP L) (hl : w.length + 1 ≤ m) (π : M.Ty PP) :
    L2 (actA PP w.prod j π) ∧ L2 (z * actA PP w.prod j π) ∧ L2 (gg * (zi * th (actA PP w.prod j π))) ∧
      L2 (gg * (zbi * thb (actA PP w.prod j π))) := by
  have hJ : ∀ w' : List (A PP (DQ PP)), w'.length ≤ m → (∀ a ∈ w', a ∈ hatSet PP L) → ∀ π,
      L2 (actA PP w'.prod j π) :=
    fun w' h1 h2 π => (memLp_two_iff_integrable_sq_norm (ev_aesm _)).2 (hD w' h1 h2 π)
  have hR : ∀ c : ℂ, L2 (opR c (actA PP w.prod j π)) := fun c => by
    have := hJ (L.R0 (c - M.aC PP π - 1 / 2) :: w) (by simp; omega)
      (fun a ha => by
        rcases List.mem_cons.1 ha with rfl | ha
        · exact Or.inl (Or.inl (Or.inr ⟨_, rfl⟩))
        · exact hw a ha) π
    rw [List.prod_cons, act_mul, raising_action hL hτ] at this
    rwa [show (M.aC PP π : ℂ) + (c - M.aC PP π - 1 / 2 + 1 / 2) = c by ring] at this
  have hV : ∀ c : ℂ, L2 (opV c (actA PP w.prod j π)) := fun c => by
    have := hJ (L.R0v (c - M.aC PP π + 1 / 2) :: w) (by simp; omega)
      (fun a ha => by
        rcases List.mem_cons.1 ha with rfl | ha
        · exact Or.inr ⟨_, rfl⟩
        · exact hw a ha) π
    rw [List.prod_cons, act_mul, raising_variant_action hL hτ] at this
    rwa [show (M.aC PP π : ℂ) + (c - M.aC PP π + 1 / 2 - 1 / 2) = c by ring] at this
  have e1 : gg * (zi * th (actA PP w.prod j π)) = -(opR 0 (actA PP w.prod j π)) := by
    simp only [opR, zero_smul, sub_zero, neg_neg]
  have e3 : gg * (zbi * thb (actA PP w.prod j π)) = opV 0 (actA PP w.prod j π) := by
    simp only [opV, zero_smul, sub_zero]
  have e4 : z * actA PP w.prod j π = opV 0 (actA PP w.prod j π) - opV 1 (actA PP w.prod j π) := by
    simp only [opV, zero_smul, one_smul, sub_zero]; abel
  refine ⟨hJ w (by omega) hw π, ?_, ?_, ?_⟩
  · rw [e4]; exact (hV 0).sub (hV 1)
  · rw [e1]; exact (hR 0).neg
  · rw [e3]; exact hV 0
end Formalism.FourierDecayAlt.P.MAx2.J0
