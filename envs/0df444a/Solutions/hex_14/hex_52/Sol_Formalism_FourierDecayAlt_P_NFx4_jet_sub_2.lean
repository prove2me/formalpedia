-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.NFx4.jet_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:04:37.447498+00:00
-- url     : https://prove2.me/submissions/66f1cf4d-7111-485b-8ba7-e720d6493c61

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_00.hex_fe.Thm_Formalism_FourierDecayAlt_P_NFx4_jet_add
import Theorems.hex_ee.hex_35.Thm_Formalism_FourierDecayAlt_P_NFx4_jet_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF
variable {U : Set ℂ}
variable {E : Type*} [AddCommGroup E] [Module ℂ E] {ζ0 : ℂ}
namespace Formalism.FourierDecayAlt.P.NFx4
theorem _root_.solution {Λ Λ' : (ℂ → ℂ) → E} (h : JetT U ζ0 Λ) (h' : JetT U ζ0 Λ') : JetT U ζ0 (fun f => Λ f - Λ' f) := by
  simpa [sub_eq_add_neg] using jet_add h (jet_neg h')
end Formalism.FourierDecayAlt.P.NFx4
