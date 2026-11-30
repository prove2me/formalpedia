-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.SX.supp_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:07:56.691921+00:00
-- url     : https://prove2.me/submissions/b06b6a5e-18a4-4c50-9211-f6af79c16477

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_41.hex_1f.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_off_zero
import Theorems.hex_2e.hex_63.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_Pj_orth
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable {P : M.Par}
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
variable (κ : (M.Ty P → ℂ) →ₐ[ℂ] A)
namespace Formalism.FourierDecayAlt.P.NFx4.SX
theorem _root_.solution {X : A} (hX : ∀ f, Commute (κ f) X) : Supp κ 0 X := by
  intro ρ σ h; rw [off_zero] at h
  rw [show Pj κ σ * X = X * Pj κ σ from (hX _).eq, mul_assoc, Pj_orth κ h, mul_zero]
end Formalism.FourierDecayAlt.P.NFx4.SX
