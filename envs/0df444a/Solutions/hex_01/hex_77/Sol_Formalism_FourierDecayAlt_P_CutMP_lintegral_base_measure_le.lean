-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.lintegral_base_measure_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T21:24:23.630149+00:00
-- url     : https://prove2.me/submissions/792597b4-c93c-4fb3-afb0-52dfaca3239b

import Definitions.hex_58.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDAsm
import Definitions.hex_10.hex_d0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnBetaFrame
import Definitions.hex_fc.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BXiAsm
import Definitions.hex_3a.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferSquareIntegrableHolds
import Theorems.hex_c8.hex_af.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_density_measurable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt MeasureTheory
open Formalism.REAL Formalism.QuantumDeterminants
open NumberField
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutMP
theorem _root_.solution {r : ℕ} {TT : ℝ} (H : MA.E r → ENNReal) :
    ∫⁻ q : MA.Qp r TT, H q.1 ∂MA.mu0 r TT ≤ ∫⁻ x in MA.Qset r TT, MA.dens0 x * H x := by
  have hQ : MeasurableSet (MA.Qset r TT) := (MA.Qset_open r TT).measurableSet
  rw [MA.mu0, lintegral_subtype_comap hQ (fun x => H x), restrict_withDensity hQ]
  exact lintegral_withDensity_le_lintegral_mul _ Formalism.FourierDecayAlt.P.MAx2.Adj.density_measurable H
end Formalism.FourierDecayAlt.P.CutMP
