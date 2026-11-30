-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.SX.ee_not_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:40:15.819283+00:00
-- url     : https://prove2.me/submissions/6e839cce-07ca-4c44-82b1-0dae9d880a41

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_41.hex_1f.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_off_zero
import Theorems.hex_8a.hex_15.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_off_eq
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
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
namespace Formalism.FourierDecayAlt.P.NFx4.SX
theorem _root_.solution {l : ℕ} (hl : l ∈ Icc 1 (P.k - 1)) (ρ : M.Ty P) : ¬ Off (ee l) ρ ρ := by
  intro h; have := off_eq h (off_zero.2 rfl) l hl; simp [ee] at this
end Formalism.FourierDecayAlt.P.NFx4.SX
