-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx2.R2.hat_cl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:24:35.895173+00:00
-- url     : https://prove2.me/submissions/9621e0a6-5784-4e5c-9a5d-8b6634907a6c

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_98.hex_ef.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_act_one
import Theorems.hex_0d.hex_4d.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Ahat0
import Theorems.hex_7b.hex_76.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Ahatv0
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_ee.hex_81.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_raising_action
import Theorems.hex_ab.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_raising_variant_action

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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx2 Formalism.FourierDecayAlt.P.MAx2.R2
open Formalism.FourierDecayAlt.MA
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory Finset
open scoped ComplexConjugate
noncomputable section
variable (b : ℕ)
variable {b}
variable {L : LevelData (A (Pb b) (DQ (Pb b))) 0} (hL : IsModelLevel (Pb b) (DQ (Pb b)) L)
include hL
namespace Formalism.FourierDecayAlt.P.MAx2.R2
theorem _root_.solution {a} (ha : a ∈ hatSet (Pb b) L) {K} {f : M.Ty (Pb b) → S (Pb b).TT} (hf : ∀ π, Cl K (f π)) (π) :
    Cl (K + 1) (actA (Pb b) a f π) := by
  rcases ha with ((⟨y, rfl⟩ | ⟨y, rfl⟩) | ⟨y, rfl⟩) | ⟨y, rfl⟩
  · rw [Ahat0, act_one]; exact (hf π).up
  · rw [raising_action hL]; exact (hf π).opR (hT b) _
  · rw [Ahatv0, act_one]; exact (hf π).up
  · rw [raising_variant_action hL]; exact (hf π).opV (hT b) _
end Formalism.FourierDecayAlt.P.MAx2.R2
