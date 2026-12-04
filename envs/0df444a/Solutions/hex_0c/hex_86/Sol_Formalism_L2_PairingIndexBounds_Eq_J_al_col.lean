-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.J.al_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:43:39.295636+00:00
-- url     : https://prove2.me/submissions/512e214c-1d7d-4b98-af95-ed5d1ffcb7a8

import Definitions.hex_de.hex_46.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_ConstCopies
import Definitions.hex_96.hex_16.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_PullIopOf
import Definitions.hex_c8.hex_d6.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_MemStandardThetaLatticeIffAdelicIdeal
import Theorems.hex_50.hex_c0.Thm_Formalism_L2_PairingIndexBounds_Eq_J_form_col
import Theorems.hex_50.hex_26.Thm_Formalism_L2_PairingIndexBounds_Eq_J_lat_col
import Theorems.hex_76.hex_94.Thm_Formalism_L2_PairingIndexBounds_Eq_J_al_prod
import Theorems.hex_1f.hex_67.Thm_Formalism_L2_Ker_Base_qInt0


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
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.J
open Formalism.MainNotions Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Eq
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Ker.Base D cc δ)
namespace Formalism.L2.PairingIndexBounds.Eq.J
theorem _root_.solution (hS : B.StdOK) (N N' : ℕ) (x : TaylorLogMetric.VC D N N') (hx : x ∈ La0 B N N') :
    TaylorLogMetric.al D (TaylorLogMetric.tor0 D cc δ) x = ∏ j, TaylorLogMetric.al D (TaylorLogMetric.tor0 D cc δ) (colE D N N' x j) :=
  al_prod x _ (form_col _ N N' x x) fun j => B.qInt0 hS N' 1 _ ((lat_col B N N' x).1 hx j)
end Formalism.L2.PairingIndexBounds.Eq.J
