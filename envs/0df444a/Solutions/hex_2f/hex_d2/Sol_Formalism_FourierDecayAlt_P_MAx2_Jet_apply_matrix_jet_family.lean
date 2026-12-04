-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx2.Jet.apply_matrix_jet_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:04:43.963646+00:00
-- url     : https://prove2.me/submissions/426d431d-b2cb-4130-bb1f-37b0fcb549a3

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_f1.hex_cf.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_isJ_sum
import Theorems.hex_ea.hex_b4.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_toSm_ev
import Theorems.hex_2d.hex_a3.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_evQ_sum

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
theorem _root_.solution {N : ℕ} (b : SlopeTestRemainingChoices (Fin N) (A P (DQ P))) (hb : b ∈ US P (Fin N))
    {X : (ℝ → ℝ) → Qp P.r P.TT → Iota P N → ℂ} (hX : JF P N X) :
    JF P N (fun φ => wordModuleApply P b (X φ)) := by
  intro i
  choose F hF hXF using hX
  refine ⟨fun φ => ∑ e', ∑ π', ((b (ixOf P N i).1 e') (ixOf P N i).2 π').1 (F (iotaOf P N e' π') φ), ?_, ?_⟩
  · exact isJ_sum P _ _ fun e' _ => isJ_sum P _ _ fun π' _ => (hb _ _ _ _) _ (hF _)
  · intro φ hφ x
    have e : ∀ e' π', toSm P (fun q' => X φ q' (iotaOf P N e' π')) = F (iotaOf P N e' π') φ := fun e' π' => by
      have : (fun q' => X φ q' (iotaOf P N e' π')) = evQ P (F (iotaOf P N e' π') φ) := funext (hXF _ φ hφ)
      rw [this, toSm_ev]
    simp only [wordModuleApply, e]
    rw [evQ_sum]
    exact Finset.sum_congr rfl fun e' _ => (evQ_sum P _ _ x).symm
end Formalism.FourierDecayAlt.P.MAx2.Jet
