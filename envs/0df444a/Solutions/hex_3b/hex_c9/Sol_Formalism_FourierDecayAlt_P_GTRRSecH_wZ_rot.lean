-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.GTRRSecH.wZ_rot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:33:50.362486+00:00
-- url     : https://prove2.me/submissions/be1ca74b-01df-44e2-a278-9c0740f45da9

import Definitions.hex_55.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRRotCut
import Definitions.hex_69.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRRSec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.GTRRSecH
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 Formalism.FourierDecayAlt.P.SettingConstruction Formalism.FourierDecayAlt.P.TwoByOneBlock Formalism.FourierDecayAlt.P.TheSec
open Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
variable {k : ℕ}
namespace Formalism.FourierDecayAlt.P.GTRRSecH
theorem _root_.solution (T T' : ℝ) (ζ e : ℂ) : wZ T T' (ζ * e) = wZ T T' ζ * e := by
  unfold wZ; ring
end Formalism.FourierDecayAlt.P.GTRRSecH
