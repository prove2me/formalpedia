-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.SquareSplitPairs.bet_phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:51:26.403307+00:00
-- url     : https://prove2.me/submissions/15aae967-a9e3-4581-90df-0dd1d11b454a

import Definitions.hex_7e.hex_97.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SquareSplitPairs_HomLMulPres
import Definitions.hex_41.hex_c5.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SquareSplitPairs_SumThreeComm
import Theorems.hex_6c.hex_05.Thm_Formalism_L2_PairingIndexBounds_Eq_SquareSplitPairs_formV_phi
import Theorems.hex_99.hex_cf.Thm_Formalism_L2_PairingIndexBounds_Eq_J_Copies_phi
import Theorems.hex_77.hex_41.Thm_Formalism_L2_PairingIndexBounds_Eq_SquareSplitPairs_phi_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical Matrix
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.SquareSplitPairs
open Formalism.MainNotions Formalism.L2.PairingIndexBounds.Eq Formalism.L2.Th1.H
variable {D : D7}
variable (D) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (N N' : ℕ)
variable {D cc δ N N'}
namespace Formalism.L2.PairingIndexBounds.Eq.SquareSplitPairs
theorem _root_.solution (e : Matrix (Fin N') (Fin N') D.host.E) (x y : TaylorLogMetric.VC D N N') :
    bet D cc δ N N' (phi e x) (phi e y) = bet D cc δ N N' x (phi (letI := D.host.cmStar; eᴴ * e) y) := by
  letI := D.host.cmStar
  have h1 : HH D cc δ N N' (phi e x) (phi e y) = HH D cc δ N N' x (phi (eᴴ * e) y) := by
    unfold HH
    rw [formV_phi, phi_mul]
  have h2 : HH D cc δ N N' (phi e y) (phi e x) = HH D cc δ N N' (phi (eᴴ * e) y) x := by
    unfold HH
    rw [formV_phi, formV_phi, ← phi_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  unfold bet cp
  rw [h1, h2]
end Formalism.L2.PairingIndexBounds.Eq.SquareSplitPairs
