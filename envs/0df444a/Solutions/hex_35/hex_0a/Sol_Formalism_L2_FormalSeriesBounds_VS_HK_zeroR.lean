-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VS.HK_zeroR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:08:03.80907+00:00
-- url     : https://prove2.me/submissions/dacc3948-d8f3-49b6-88b6-4410ff65ebdd

import Definitions.hex_21.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsE
import Definitions.hex_f6.hex_96.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsU
import Theorems.hex_11.hex_92.Thm_Formalism_L2_FormalSeriesBounds_VP_hAt_zero_right
import Theorems.hex_33.hex_63.Thm_Formalism_L2_FormalSeriesBounds_VS_EK_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open Formalism.L2.FormalSeriesBounds.VS
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {d : ℕ} [NeZero d]
  {Orb : Type} [Fintype Orb] {I0 : Orb → Type} [∀ o, Fintype (I0 o)]
variable (Y : FBChart C V O dd) (p : ∀ o, SelfData Y d (I0 o))
namespace Formalism.L2.FormalSeriesBounds.VS
theorem _root_.solution (κ : WVO (IS I0) → C) : HK Y p κ 0 = 0 := by
  show VP.hAt Y (EK Y p κ) (EK Y p 0) = 0
  rw [EK_zero]
  exact VP.hAt_zero_right (Y := Y) (cc_EK Y p κ)
end Formalism.L2.FormalSeriesBounds.VS
