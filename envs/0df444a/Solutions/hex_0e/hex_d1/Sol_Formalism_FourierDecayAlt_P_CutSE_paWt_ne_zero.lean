-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.paWt_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T14:27:24.712933+00:00
-- url     : https://prove2.me/submissions/923844af-1821-4153-8ded-979e337c3c41

import Definitions.hex_15.hex_e1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSCoordAdj
import Definitions.hex_b7.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSIpInt
import Definitions.hex_f1.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CsliceContDiffAt
import Definitions.hex_df.hex_8f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSPAdj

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
theorem _root_.solution {n : ℕ} {c : Fin n → ℂ} (hc : ∀ i, c i ≠ 0) : paWt n c ≠ 0 := by
  unfold paWt
  rw [Finset.prod_ne_zero_iff]
  intro j _
  exact inv_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr (hc j)))
end Formalism.FourierDecayAlt.P.CutSE
