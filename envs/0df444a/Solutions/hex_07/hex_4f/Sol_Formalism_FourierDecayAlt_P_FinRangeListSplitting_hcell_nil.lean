-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.FinRangeListSplitting.hcell_nil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:57:22.084435+00:00
-- url     : https://prove2.me/submissions/85f9b4fc-adcc-4184-a5e9-44cf87f2c0fe

import Definitions.hex_d2.hex_f2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BasePointMemDomain
import Definitions.hex_db.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbRadHeadOf
import Definitions.hex_75.hex_51.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameTransport
import Definitions.hex_45.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftMemMatrixAlgebra
import Definitions.hex_cb.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CastMIotaSelf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.FinRangeListSplitting
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.PBH
namespace Formalism.FourierDecayAlt.P.FinRangeListSplitting
theorem _root_.solution {n : ℕ} (hn : n = 0) (c : Fin n → ℂ) : PBI.hcell c = [] := by
  subst hn; rfl
end Formalism.FourierDecayAlt.P.FinRangeListSplitting
