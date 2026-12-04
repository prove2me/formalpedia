-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SA.dR_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:38:09.535989+00:00
-- url     : https://prove2.me/submissions/7b5f87a7-60f7-4b92-a203-eb9656781386

import Definitions.hex_b5.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAStarOp2
import Definitions.hex_f0.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAStarOpFundQ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA MeasureTheory
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SA
open Formalism.FourierDecayAlt.P.MAx2.Adj
noncomputable section
variable {r : ℕ} {TT : ℝ}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SA
theorem _root_.solution {x : E r} (hx : x ∈ Qset r TT) : 0 < dR x := by
  unfold dR
  exact Finset.prod_pos fun l _ => inv_pos.2 (Complex.normSq_pos.2 (hx.1 l))
end Formalism.FourierDecayAlt.P.CutMP.JA.SA
