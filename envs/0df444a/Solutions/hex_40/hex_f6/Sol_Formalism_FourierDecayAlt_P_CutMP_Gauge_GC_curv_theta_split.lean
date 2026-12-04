-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.curv_theta_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T18:22:32.865152+00:00
-- url     : https://prove2.me/submissions/9dfe6ce5-eaa1-476d-b324-c029c836c425

import Definitions.hex_e0.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvCut
import Definitions.hex_86.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvBlock

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
noncomputable section
open Formalism.FourierDecayAlt.P.NFx4.NO
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] (d : Q.NFData P A)
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
theorem _root_.solution : ThetaC d = curvTh0 d + curvK d := by
  unfold ThetaC curvTh0 curvK; abel
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
