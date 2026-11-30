-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.exp_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:47:21.169438+00:00
-- url     : https://prove2.me/submissions/e4fb7938-2834-4196-b292-ae300165e32c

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
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF Formalism.FourierDecayAlt.P.Qx2 Formalism.FourierDecayAlt.P.Qx5
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {i : Fin (r + 1)} {D : Set (Mx k r)}
  {U : Set ℂ} (z z' : Fin (2 * r + k + 1) → ℂ)
namespace Formalism.FourierDecayAlt.P.NFx4
theorem _root_.solution (hD : IsOpen D) {T S : Module.End ℂ (VS k r i D E)} (hT : Exp z z' hD U T) (hS : Exp z z' hD U S) :
    Exp z z' hD U (T + S) := by
  obtain ⟨ι, _, w, Tw, h⟩ := hT
  obtain ⟨ι', _, w', Sw, h'⟩ := hS
  refine ⟨ι ⊕ ι', inferInstance, Sum.elim w w', Sum.elim Tw Sw, fun f hf => ?_⟩
  rw [add_mul, h f hf, h' f hf, Fintype.sum_sum_type]
  rfl
end Formalism.FourierDecayAlt.P.NFx4
