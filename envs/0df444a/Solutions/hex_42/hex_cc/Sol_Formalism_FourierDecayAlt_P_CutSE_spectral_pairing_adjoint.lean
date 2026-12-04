-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.spectral_pairing_adjoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T16:06:00.328579+00:00
-- url     : https://prove2.me/submissions/1fe43dcc-3da4-4a9d-8f02-972ed212449b

import Definitions.hex_15.hex_e1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSCoordAdj
import Definitions.hex_b7.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSIpInt
import Definitions.hex_f1.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CsliceContDiffAt
import Definitions.hex_df.hex_8f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSPAdj
import Theorems.hex_81.hex_e5.Thm_Formalism_FourierDecayAlt_P_CutSE_rAdj_p
import Theorems.hex_6a.hex_60.Thm_Formalism_FourierDecayAlt_P_CutSE_rAdj_pb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution : RDSPAdj := by
  intro Wp Wq _ _ _ _ _ _ P z z' π π' X μ L st l0 D hD _ _ _ _ _ _ _ l
  obtain ⟨hp, hpb, -⟩ := hD.2.2.1
  rw [hp l, hpb l]
  exact ⟨rAdj_p X hD.2.1 l, rAdj_pb X hD.2.1 l⟩
end Formalism.FourierDecayAlt.P.CutSE
