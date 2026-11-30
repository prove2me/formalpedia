-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.cN_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:35:44.659736+00:00
-- url     : https://prove2.me/submissions/ad65b3d5-b549-4250-b692-fedd1685086d

import Definitions.hex_f4.hex_ad.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_InterpolationHolds
import Definitions.hex_1f.hex_05.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_FockRSmulLeft
import Theorems.hex_e3.hex_c2.Thm_Formalism_L2_G_Model_TS_Top_hWNorm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.MainNotions.G
namespace Formalism.L2.PairingIndexBounds.Ent
theorem _root_.solution (K : Type) [Field K] [CharZero K] {n : ℕ} (ν : Fin n → ℕ) : cN K ν ≠ 0 := by
  obtain ⟨N, hN, h⟩ := Top.hWNorm n n le_rfl ν
  unfold cN
  rw [h K]
  exact_mod_cast hN.ne'
end Formalism.L2.PairingIndexBounds.Ent
