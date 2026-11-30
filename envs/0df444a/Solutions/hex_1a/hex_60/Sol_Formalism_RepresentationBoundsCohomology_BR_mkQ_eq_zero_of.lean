-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.BR.mkQ_eq_zero_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:51:28.92793+00:00
-- url     : https://prove2.me/submissions/2c86d7fc-2603-498f-8e14-e7ab98c7a0f6

import Definitions.hex_74.hex_62.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_ImportsAlt
import Definitions.hex_59.hex_d7.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_SmulYGenEqZero
import Theorems.hex_b8.hex_50.Thm_Formalism_RepresentationBoundsCohomology_BR_mkQ_cobZ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.BR
open Formalism.NG
variable {O : Type*} [CommRing O] {G : Type*} [Group G] {M : Type*} [AddCommGroup M] [Module O M]
namespace Formalism.RepresentationBoundsCohomology.BR
theorem _root_.solution (ρ : Representation O G M) (z : coZ1s ρ) (v : M)
    (h : ∀ g, (z : G → M) g = ρ g v - v) :
    (Submodule.mkQ ((coB1 ρ).comap (coZ1s ρ).subtype) z : H1z ρ) = 0 := by
  have hz : z = cobZ ρ v := Subtype.ext (funext h)
  rw [hz]
  exact mkQ_cobZ ρ v
end Formalism.RepresentationBoundsCohomology.BR
