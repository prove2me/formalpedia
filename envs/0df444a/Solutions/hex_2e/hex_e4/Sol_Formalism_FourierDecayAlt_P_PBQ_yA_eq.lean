-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBQ.yA_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T15:53:52.782261+00:00
-- url     : https://prove2.me/submissions/98452824-867b-4381-8c3b-b4c4e72ed5d8

import Definitions.hex_f6.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerBlockActionInvariant
import Definitions.hex_30.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SigmaFiniteOfHaar
import Definitions.hex_02.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormRankZeroApply
import Definitions.hex_2f.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StrictUpperNeg
import Definitions.hex_ba.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NegMulCCancel
import Theorems.hex_70.hex_be.Thm_Formalism_FourierDecayAlt_P_B6_inv_eq_hermitian_form_conjTranspose


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBQ
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k p ρ n : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable {Bj : B.RealPlaceData k ρ Wp Wq}
namespace Formalism.FourierDecayAlt.P.PBQ
theorem _root_.solution {q : Mt k ρ × Mt k ρ}
    (hq : (Matrix.of q.1 : B.Mat k ρ) ∈ UWset k ρ Bj.z ∧ (Matrix.of q.2 : B.Mat k ρ) ∈ Nset k ρ) :
    yA q = (Matrix.of q.1 : B.Mat k ρ)⁻¹ * (Matrix.of q.2 : B.Mat k ρ)⁻¹ := by
  unfold yA
  rw [Formalism.FourierDecayAlt.P.B6.inv_eq_hermitian_form_conjTranspose hq.1.1, Formalism.FourierDecayAlt.P.B6.inv_eq_hermitian_form_conjTranspose hq.2.1]
end Formalism.FourierDecayAlt.P.PBQ
