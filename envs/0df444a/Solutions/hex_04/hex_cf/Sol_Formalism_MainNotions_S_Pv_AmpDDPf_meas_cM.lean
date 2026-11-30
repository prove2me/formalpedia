-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.AmpDDPf.meas_cM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T16:46:10.76865+00:00
-- url     : https://prove2.me/submissions/50d408c2-fc3e-40af-b4d7-6ccb3ca2fda0

import Definitions.hex_ec.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_NormPsiOne
import Definitions.hex_6d.hex_92.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_MeasurableMulInvInv
import Theorems.hex_f3.hex_88.Thm_Formalism_FourierDecayAlt_P_B6_isClosed_GV
import Theorems.hex_17.hex_fe.Thm_Formalism_FourierDecayAlt_P_B7_isClosed_GV
import Theorems.hex_ee.hex_ab.Thm_Formalism_FourierDecayAlt_P_B7_meas_ind
import Theorems.hex_44.hex_1e.Thm_Formalism_FourierDecayAlt_P_S3dx4_sigma_contOn
import Theorems.hex_bd.hex_02.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_meas_ind
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.AmpDDPf
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}
attribute [local instance] Formalism.FourierDecayAlt.P.B7.properFD
variable {H Wp : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup Wp]
  [InnerProductSpace ℂ Wp]
namespace Formalism.MainNotions.S.Pv.AmpDDPf
theorem _root_.solution {ε : Fin (2 * r + k + 1) → Bool} {lam : Fin (2 * r + k + 1) → ℝ}
    {σ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (H →L[ℂ] H)}
    (hσ : PI.UpqRep.IsDSHpk k r ε lam σ) (v w0 : H) : Measurable (cM (k := k) (r := r) σ v w0) := by
  have h1 : ContinuousOn (fun g : Mt k r => σ (Matrix.of g) w0) {g : Mt k r | Matrix.of g ∈ UH (Hpk k r)} :=
    Formalism.FourierDecayAlt.P.S3dx4.sigma_contOn hσ w0
  exact Formalism.FourierDecayAlt.P.B7.meas_ind Formalism.FourierDecayAlt.P.B7.isClosed_GV.measurableSet (continuousOn_const.inner h1)
end Formalism.MainNotions.S.Pv.AmpDDPf
