-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.CutEXMT.Wm_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:03:23.289867+00:00
-- url     : https://prove2.me/submissions/6fd7adca-cb7e-4dc8-b9e7-cce77096d077

import Definitions.hex_b4.hex_15.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMkTopCut
import Definitions.hex_37.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerParabolicCoordinates
import Definitions.hex_fd.hex_ad.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMTA
import Theorems.hex_41.hex_3c.Thm_Formalism_FourierDecayAlt_P_CutEXMT_Wm_ut
import Theorems.hex_6d.hex_4c.Thm_Formalism_FourierDecayAlt_P_CutEXMT_Wm_spec
import Theorems.hex_d9.hex_62.Thm_Formalism_FourierDecayAlt_P_CutEXMT_Wm_unique
import Theorems.hex_76.hex_72.Thm_Formalism_FourierDecayAlt_P_CutEXMT_gram_mul
import Theorems.hex_19.hex_d0.Thm_Formalism_FourierDecayAlt_P_C2x2_ut_det
import Theorems.hex_ed.hex_ac.Thm_Formalism_FourierDecayAlt_P_C2x2_ut_inv
import Theorems.hex_8e.hex_e4.Thm_Formalism_FourierDecayAlt_P_C2x2_ut_mul
import Theorems.hex_8a.hex_8b.Thm_Formalism_FourierDecayAlt_P_C2x2_ut_unit
import Theorems.hex_3d.hex_02.Thm_PI_StabPairs_Conv_ut_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutEXMT
open Formalism.FourierDecayAlt
variable {n : ℕ}
namespace Formalism.FourierDecayAlt.P.CutEXMT
theorem _root_.solution {Z u : Matrix (Fin n) (Fin n) ℂ} (hZ : Z.det ≠ 0) (hu : u ∈ C2.UTset n) :
    Wm (Z * u) = u⁻¹ * Wm Z := by
  have hZu : (Z * u).det ≠ 0 := by rw [Matrix.det_mul, C2x2.ut_det hu, mul_one]; exact hZ
  refine (Wm_unique hZu (C2x2.ut_mul (C2x2.ut_inv hu) (Wm_ut Z)) ?_).symm
  intro l j hlj
  rw [gram_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ (C2x2.ut_unit hu), Matrix.mul_assoc,
    Matrix.mul_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i.val ≤ l.val
  · rw [Wm_spec hZ i j (by omega), mul_zero]
  · rw [Matrix.conjTranspose_apply, hu.1 i l (by show l.val < i.val; omega), star_zero, zero_mul]
end Formalism.FourierDecayAlt.P.CutEXMT
