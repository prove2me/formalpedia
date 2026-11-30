-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.QrCap.fr_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:01:04.009496+00:00
-- url     : https://prove2.me/submissions/0119dca2-0fea-4a98-bfef-a15aae72346b

import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_6a.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightUniqueness_UnitaryOfBlockWMem
import Definitions.hex_75.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SingleMulVecOne
import Theorems.hex_19.hex_68.Thm_Formalism_FourierDecayAlt_P_QrCap_inWb_bvec_wI
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_c2.hex_d7.Thm_Formalism_FourierDecayAlt_P_Qx8_herm_UH
import Theorems.hex_57.hex_0f.Thm_Formalism_FourierDecayAlt_P_Qx8_herm_wI
import Theorems.hex_3a.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx8_inWb_bvec_wI
import Theorems.hex_d5.hex_10.Thm_Formalism_FourierDecayAlt_P_Qx8_inWb_mulVec
import Theorems.hex_26.hex_7a.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_UH
import Theorems.hex_5b.hex_91.Thm_P2M_Formalism_FourierDecayAlt_P_Qx8_herm_smul_right__34189a3fdce0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P.QrD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.QrCap
variable {k r : ℕ}
variable {z : Fin (2 * r + k + 1) → ℂ} {g : Mx k r}
namespace Formalism.FourierDecayAlt.P.QrCap
theorem _root_.solution (hgU : g ∈ UH (Hpk k r))
    (hgfix : ∀ a : Fin r, g *ᵥ bvec (eI k r a) = bvec (eI k r a) ∧ g *ᵥ bvec (esI k r a) = bvec (esI k r a))
    (s : ℂ) (hgz : g *ᵥ (s • bvec (wI k r (Fin.last k))) = z) : IsFrameOf k r [z] (fr k r g) := by
  refine ⟨fun a => ?_, fun a b => ?_, fun a v hv => ?_⟩
  · exact Qx8.inWb_mulVec (show g ∈ Glev k r (Fin.last r) from ⟨hgU, fun c _ => hgfix c⟩) (inWb_bvec_wI _)
  · unfold fr
    rw [Qx8.herm_UH hgU, Qx8.herm_wI]
    by_cases h : a = b
    · subst h
      rw [if_pos rfl, if_pos rfl, if_neg (Fin.castSucc_lt_last a).ne]
    · rw [if_neg (fun e => h (Fin.castSucc_injective _ e)), if_neg h]
  · rw [List.mem_singleton] at hv
    subst hv
    unfold fr
    rw [← hgz, Qx8.herm_UH hgU, Qx8.herm_smul_right', Qx8.herm_wI, if_neg (Fin.castSucc_lt_last a).ne, mul_zero]
end Formalism.FourierDecayAlt.P.QrCap
