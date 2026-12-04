-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.SquareSplitPairs.good_of_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:51:34.462078+00:00
-- url     : https://prove2.me/submissions/64525283-4afd-465f-83aa-dd9771b162f7

import Definitions.hex_7e.hex_97.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SquareSplitPairs_HomLMulPres
import Definitions.hex_41.hex_c5.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SquareSplitPairs_SumThreeComm
import Theorems.hex_74.hex_54.Thm_Formalism_L2_PairingIndexBounds_Eq_SquareSplitPairs_good_of_law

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
theorem _root_.solution {Y : AddSubgroup (TaylorLogMetric.VC D N N')} (hsc : IsSemiChar (HH D cc δ N N') Y (TaylorLogMetric.al D (TaylorLogMetric.tor0 D cc δ)))
    (hq : ∀ z ∈ Y, ∃ m : ℤ, qq D cc δ N N' z = m) {x y : TaylorLogMetric.VC D N N'} (hx : x ∈ Y) (hy : y ∈ Y) :
    Good D cc δ N N' x y := by
  obtain ⟨mx, hmx⟩ := hq x hx
  obtain ⟨my, hmy⟩ := hq y hy
  obtain ⟨mxy, hmxy⟩ := hq (x + y) (Y.add_mem hx hy)
  exact good_of_law hmx hmy hmxy (hsc.2 x hx y hy)
end Formalism.L2.PairingIndexBounds.Eq.SquareSplitPairs
