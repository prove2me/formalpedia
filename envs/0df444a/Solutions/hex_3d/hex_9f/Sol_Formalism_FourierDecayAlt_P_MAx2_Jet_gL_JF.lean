-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx2.Jet.gL_JF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T13:39:06.249988+00:00
-- url     : https://prove2.me/submissions/7aa5a505-4052-4a33-82c2-201fc94bb5a6

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_97.hex_5b.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_g_mem
import Theorems.hex_2f.hex_d2.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_apply_matrix_jet_family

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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx2 Formalism.FourierDecayAlt.P.MAx2.Jet
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
noncomputable section
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.MAx2.Jet
theorem _root_.solution (l : ℕ) {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L) (w : List ℝ) (Y : ℝ)
    {X : (ℝ → ℝ) → Qp P.r P.TT → Iota P w.length → ℂ} (hX : JF P w.length X) :
    JF P (w.length + 1) (fun φ => gL P l L w Y (X φ)) := by
  rintro ⟨b, i⟩
  cases b
  · obtain ⟨F, hF, h⟩ := apply_matrix_jet_family P _ (g_mem P l hL w Y).1 hX i
    exact ⟨F, hF, fun φ hφ x => h φ hφ x⟩
  · obtain ⟨F, hF, h⟩ := apply_matrix_jet_family P _ (g_mem P l hL w Y).2 hX i
    exact ⟨F, hF, fun φ hφ x => h φ hφ x⟩
end Formalism.FourierDecayAlt.P.MAx2.Jet
