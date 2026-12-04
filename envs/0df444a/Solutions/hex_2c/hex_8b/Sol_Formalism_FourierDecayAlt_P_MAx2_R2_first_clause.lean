-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx2.R2.first_clause
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:10:58.896274+00:00
-- url     : https://prove2.me/submissions/e2cc1b9b-af79-4d26-94b4-07068fd8ac0d

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_ba.hex_65.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_low_real
import Theorems.hex_9f.hex_87.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_form_low
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_1a.hex_9a.Thm_Formalism_FourierDecayAlt_P_word_matrix_entry_one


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx2 Formalism.FourierDecayAlt.P.MAx2.R2
open Formalism.FourierDecayAlt.MA
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd Formalism.YangianSpanCharacter.T Matrix
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
namespace Formalism.FourierDecayAlt.P.MAx2.R2
theorem _root_.solution {S : Type} [Fintype S] [DecidableEq S] (w : List (Letter ℂ S)) (hw : Good w) (s : List (Site A))
    (QQ : ℂ → M2 A) (h : SitesOK QQ s) :
    ∑ e, ∑ e', star (uw s w e) * RRw QQ w e e' * uw s w e' = (w.reverse.map fun a => C0 QQ s a.pt).prod := by
  have h1 := congrFun (congrFun (form_low w hw s QQ h) e1) e1
  rw [Formalism.FourierDecayAlt.P.word_matrix_entry_one ℂ A S _ w hw] at h1
  have h2 : (w.reverse.map fun l => low QQ s l.pt 0 0) = w.reverse.map fun a => C0 QQ s a.pt := by
    refine List.map_congr_left fun l hl => ?_
    rw [low_real s QQ l.pt (hw.2.1 l (List.mem_reverse.1 hl))]
    simp only [C0, v0, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [← h2, ← h1]
  simp only [uw, Matrix.mul_apply, Matrix.star_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
end Formalism.FourierDecayAlt.P.MAx2.R2
