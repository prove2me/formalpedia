-- Prove2me | solution 1 for UpperTheory.V.Stk.sumEl_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:28:41.097318+00:00
-- url     : https://prove2.me/submissions/9cd21732-7665-47a0-92ff-887ab0d3e506

import Definitions.hex_15.hex_87.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_BernoulliNumbers_MapGenBChar
import Definitions.hex_56.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_SamePrimesMulPow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open UpperTheory UpperTheory.V UpperTheory.V.Stk
open UpperTheory.V.Bern
variable {G Γ : Type} [Group G] [Group Γ]
namespace UpperTheory.V.Stk
theorem _root_.solution {R : Type} [CommRing R] {M : ℕ} [NeZero M] (φ : (ZMod M)ˣ →* Γ) (f g : ZMod M → R) :
    sumEl φ (fun b => f b + g b) = sumEl φ f + sumEl φ g := by
  simp only [sumEl, MonoidAlgebra.single_add, Finset.sum_add_distrib]
end UpperTheory.V.Stk
