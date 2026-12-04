-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx2.Jet.base_JF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:10:58.847158+00:00
-- url     : https://prove2.me/submissions/68afbca4-af00-4c2e-8bc2-d1278eef88f4

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_ca.hex_77.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_ev_Phi
import Theorems.hex_cf.hex_04.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_evQ_mul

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
theorem _root_.solution (j : M.Ty P → SmQ P.r P.TT) : JF P 0 (fun φ => LE.mulF (baseQ P) φ (ju P j)) := by
  intro π
  refine ⟨fun φ => Phi P φ 0 * j π, ⟨1, fun _ => 0, fun _ => j π, fun φ hφ => by simp⟩, fun φ hφ x => ?_⟩
  rw [evQ_mul, ev_Phi P hφ]
  simp only [LE.mulF, ju, LE.ld, iteratedDeriv_zero, Real.exp_log (Gq_pos P x)]
  rfl
end Formalism.FourierDecayAlt.P.MAx2.Jet
