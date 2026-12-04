-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBG.uInv_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T18:15:27.068852+00:00
-- url     : https://prove2.me/submissions/2f773dd4-402f-45c5-a489-e47796d1243f

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_1b.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveDensityModerateGrowth
import Definitions.hex_bd.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGCongr
import Definitions.hex_b3.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBFVnice
import Definitions.hex_e6.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGWave
import Theorems.hex_d2.hex_57.Thm_Formalism_FourierDecayAlt_P_PBG_uInv_add_smul
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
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
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k ρ : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.PBG
theorem _root_.solution (s : ℂ) (w : List C.Letter) :
    KB.uInv s w (0 : Wd.Ix (Fin w.length) → B.Mat k ρ → (Wq →L[ℂ] Wp)) = 0 := by
  have h := uInv_add_smul s w (0 : Wd.Ix (Fin w.length) → B.Mat k ρ → (Wq →L[ℂ] Wp)) 0 1
  rw [one_smul, add_zero] at h
  have h2 : KB.uInv s w (0 : Wd.Ix (Fin w.length) → B.Mat k ρ → (Wq →L[ℂ] Wp)) + 0 =
      KB.uInv s w 0 + KB.uInv s w 0 := by rw [add_zero]; rw [one_smul] at h; exact h
  exact (add_left_cancel h2).symm
end Formalism.FourierDecayAlt.P.PBG
