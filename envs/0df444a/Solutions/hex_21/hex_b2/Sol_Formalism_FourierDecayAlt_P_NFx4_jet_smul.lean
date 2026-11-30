-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.jet_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:40:04.323199+00:00
-- url     : https://prove2.me/submissions/fa92b24e-1a3e-44e6-9a7b-8bfc1de6b916

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts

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
theorem _root_.solution {Λ : (ℂ → ℂ) → E} (h : JetT U ζ0 Λ) (c : ℂ) : JetT U ζ0 (fun f => c • Λ f) := by
  obtain ⟨ι, _, w, e, h⟩ := h
  refine ⟨ι, inferInstance, w, fun i => c • e i, fun f hf => ?_⟩
  show c • Λ f = _
  rw [h f hf, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_comm]
end Formalism.FourierDecayAlt.P.NFx4
