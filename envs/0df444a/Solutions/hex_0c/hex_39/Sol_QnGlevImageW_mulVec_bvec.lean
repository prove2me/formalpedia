-- Prove2me | solution 1 for QnGlevImageW.mulVec_bvec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T04:43:00.586049+00:00
-- url     : https://prove2.me/submissions/d1426888-8c49-48f3-9d0d-8d2bfcd27b17

import Mathlib
import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_4f.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelImageArithmetic_GlevImageOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open QnGlevImageW
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
namespace QnGlevImageW
theorem _root_.solution {m : ℕ} (g : Matrix (Fin m) (Fin m) ℂ) (q : Fin m) :
    g *ᵥ bvec q = fun p => g p q := by
  ext p
  simp [bvec, Matrix.mulVec_single]
end QnGlevImageW
