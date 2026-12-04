-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx2.Jet.frame_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T12:36:52.691903+00:00
-- url     : https://prove2.me/submissions/b8486599-adc9-470c-ac13-748ccd8ea230

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_61.hex_3e.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_gen_mem
import Theorems.hex_ba.hex_0f.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_sc_mem
import Theorems.hex_85.hex_36.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_kap_mem
import Theorems.hex_bf.hex_4a.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_SS_mem
import Theorems.hex_dc.hex_b6.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_lev_mem
import Theorems.hex_22.hex_78.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_io_mem
import Theorems.hex_9a.hex_de.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_insert_matrix_mem
import Theorems.hex_a8.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_lt
import Theorems.hex_2a.hex_b2.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_SS_mem
import Theorems.hex_fd.hex_d5.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_kap_mem
import Theorems.hex_9d.hex_9c.Thm_Formalism_FourierDecayAlt_P_MAx1_hgi
import Theorems.hex_61.hex_01.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_lt
import Theorems.hex_85.hex_bd.Thm_Formalism_FourierDecayAlt_P_Mx8_SS_mem
import Theorems.hex_c0.hex_4f.Thm_Formalism_FourierDecayAlt_P_Mx8_kap_mem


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx2 Formalism.FourierDecayAlt.P.MAx2.Jet
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
noncomputable section
variable (P : M.Par)
variable {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.MAx2.Jet
theorem _root_.solution (l : ℕ) {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L) :
    ∀ w : List (Letter ℂ S), (∀ Y, (ofWord L (startM P (DQ P) l) w).ee Y ∈ US P S) ∧
      (∀ Y, (ofWord L (startM P (DQ P) l) w).x Y ∈ US P S) ∧ (∀ Y, (ofWord L (startM P (DQ P) l) w).xi Y ∈ US P S)
  | [] => by
    obtain ⟨-, -, -, -, -, -, hz, hzi, hzb, hzbi, hg, hgi, hn, hns⟩ := lev_mem P hL
    refine ⟨fun Y => io_mem P ?_, fun Y => io_mem P (kap_mem P _), fun Y => io_mem P (kap_mem P _)⟩
    show eeA P (DQ P) Y ∈ TS P
    refine mul_mem (mul_mem (sc_mem P (gen_mem P (by simp [DAlg.gens]))) (sc_mem P (gen_mem P (by simp [DAlg.gens]))))
      (Subalgebra.sum_mem _ fun j _ => mul_mem (kap_mem P _) (SS_mem P j))
  | lt :: w => by
    obtain ⟨he, hx, hxi⟩ := solution l hL w
    obtain ⟨-, -, -, -, -, -, hz, hzi, hzb, hzbi, hg, hgi, hn, hns⟩ := lev_mem P hL
    have htz : (tz L : SlopeTestRemainingChoices S (A P (DQ P))) ∈ US P S := io_mem P (Subalgebra.smul_mem _ hzbi _)
    have hDD : ∀ Y Ya, (ofWord L (startM P (DQ P) l) w).DD Y Ya ∈ US P S := fun Y Ya =>
      Subalgebra.smul_mem _ (sub_mem (he Y) (he Ya)) _
    have h1 : (1 : SlopeTestRemainingChoices S (A P (DQ P))) ∈ US P S := Subalgebra.one_mem _
    have h0 : (0 : SlopeTestRemainingChoices S (A P (DQ P))) ∈ US P S := Subalgebra.zero_mem _
    simp only [ofWord]
    split_ifs
    · refine ⟨fun Y => ?_, fun Y => ?_, fun Y => ?_⟩
      · exact insert_matrix_mem P _ _ _ _ _ (add_mem (sub_mem (he Y) (hDD Y _)) htz) (neg_mem (Subalgebra.smul_mem _ h1 _)) h0
          (mul_mem (mul_mem (hxi _) (he Y)) (hx _))
      · exact mul_mem (hx Y) (insert_matrix_mem P _ _ _ _ _ (Subalgebra.smul_mem _ h1 _) h0 h0 h1)
      · exact mul_mem (hxi Y) (insert_matrix_mem P _ _ _ _ _ (Subalgebra.smul_mem _ h1 _) h0 h0 h1)
    · refine ⟨fun Y => ?_, fun Y => ?_, fun Y => ?_⟩
      · exact insert_matrix_mem P _ _ _ _ _ (he Y) h0 (neg_mem (Subalgebra.smul_mem _ (mul_mem (hxi _) (hxi _)) _))
          (add_mem (sub_mem (mul_mem (mul_mem (hxi _) (he Y)) (hx _)) (hDD Y _)) htz)
      · exact mul_mem (hx Y) (insert_matrix_mem P _ _ _ _ _ (Subalgebra.smul_mem _ h1 _) h0 h0 h1)
      · exact mul_mem (hxi Y) (insert_matrix_mem P _ _ _ _ _ (Subalgebra.smul_mem _ h1 _) h0 h0 h1)
end Formalism.FourierDecayAlt.P.MAx2.Jet
