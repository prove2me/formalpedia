-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.StabilizerDisintegration.OF.meas_utc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:25:43.344131+00:00
-- url     : https://prove2.me/submissions/c11f1f09-11a5-4572-a64a-14b5c3e1d40f

import Definitions.hex_4c.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightStabilizerMem
import Definitions.hex_a7.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasMOfCont
import Definitions.hex_02.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormRankZeroApply
import Definitions.hex_b3.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasMUpper
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_03.hex_e2.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_MM_measM_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.OF
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.StabilizerDisintegration.OD Formalism.FourierDecayAlt.P.StabilizerDisintegration.MM
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.StabilizerDisintegration.OF
theorem _root_.solution {X : Type*} [MeasurableSpace X] {m : ℕ} {A : X → Matrix (Fin m) (Fin m) ℂ} (hA : MeasM A) :
    Measurable fun x => utc (A x) := by
  rw [measM_iff] at hA
  exact measurable_pi_lambda _ fun q => hA q.1.1 q.1.2
end Formalism.FourierDecayAlt.P.StabilizerDisintegration.OF
