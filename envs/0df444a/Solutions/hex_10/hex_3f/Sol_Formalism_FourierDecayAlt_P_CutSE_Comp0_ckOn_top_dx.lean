-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.Comp0.ckOn_top_dx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T16:14:37.693775+00:00
-- url     : https://prove2.me/submissions/1e566871-832c-4df2-8f55-8fba2906f1e3

import Definitions.hex_b3.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSOpR
import Definitions.hex_3c.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFOpOKMulGPf
import Definitions.hex_ff.hex_b6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellVanishingOfCommute
import Definitions.hex_d3.hex_99.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SpectralCompositionZero
import Theorems.hex_d0.hex_79.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_CkOn_Dx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped Matrix ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutSE.Comp0
variable {k r : ℕ} {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E']
  [NormedSpace ℂ E']
namespace Formalism.FourierDecayAlt.P.CutSE.Comp0
theorem _root_.solution {UU : Set (B.Mat k r)} {x : Bool × B.Mat k r} (hx : B.inLie k r x.2) {f : B.Mat k r → E}
    (hf : B.CkOn ⊤ UU f) : B.CkOn ⊤ UU (BetaSesquilinearity.Dx x f) :=
  BetaSesquilinearity.CkOn_Dx (m := ⊤) hx (by rw [top_add]; exact hf)
end Formalism.FourierDecayAlt.P.CutSE.Comp0
