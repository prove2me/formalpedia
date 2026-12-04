-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.J.lat0IsLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:43:13.365091+00:00
-- url     : https://prove2.me/submissions/096f5d7d-c80b-4238-9754-dec02d5a07ce

import Definitions.hex_b6.hex_95.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_LineOfSpans
import Definitions.hex_d4.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_FinitelyGeneratedModPow
import Definitions.hex_8e.hex_48.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_ZeroInjectionMemFourthPower
import Theorems.hex_13.hex_67.Thm_Formalism_L2_PairingIndexBounds_Eq_J_isLat_powLat
import Theorems.hex_c2.hex_ad.Thm_Formalism_L2_PairingIndexBounds_Eq_J_isLat_lamM
import Theorems.hex_fb.hex_fc.Thm_Formalism_L2_Ker_Base_lat0OK


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.J
open Formalism.MainNotions Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Eq
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {B : Ker.Base D cc δ}
namespace Formalism.L2.PairingIndexBounds.Eq.J
theorem _root_.solution (hS : B.StdOK) (N N' : ℕ) : Lat0IsLat B N N' := by
  have h := B.lat0OK N N'
  unfold Ker.Base.Lat0OK at h
  unfold Lat0IsLat
  show IsLat (TaylorLogMetric.La D B.tor (StandardLatticesGL3.stdL D N) (StandardLatticesGL3.stdL D N'))
  rw [h]
  exact isLat_powLat B.lamM (isLat_lamM hS) N N'
end Formalism.L2.PairingIndexBounds.Eq.J
