-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBH.continuous_levM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:01:10.910438+00:00
-- url     : https://prove2.me/submissions/2eba1149-b3c7-4625-9d83-4b7f369c526d

import Definitions.hex_ec.hex_0f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousZetaL
import Definitions.hex_fd.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasurableEmbeddingLevM
import Theorems.hex_78.hex_52.Thm_Formalism_FourierDecayAlt_P_B2x2_levM_cont
import Theorems.hex_1f.hex_6d.Thm_Formalism_FourierDecayAlt_P_B2x7_levM_cont
import Theorems.hex_ec.hex_ea.Thm_Formalism_FourierDecayAlt_P_B2x9_levM_cont
import Theorems.hex_7a.hex_c7.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_levM_cont


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff ENNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k ρ : ℕ}
namespace Formalism.FourierDecayAlt.P.PBH
theorem _root_.solution : Continuous (B2.levM k ρ) := by
  exact Formalism.FourierDecayAlt.P.LongWeylElement.levM_cont k ρ
end Formalism.FourierDecayAlt.P.PBH
