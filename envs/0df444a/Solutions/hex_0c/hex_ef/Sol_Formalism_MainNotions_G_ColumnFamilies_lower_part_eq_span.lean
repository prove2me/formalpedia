-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.lower_part_eq_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:00:56.06257+00:00
-- url     : https://prove2.me/submissions/620db27d-3fb4-4731-a9e1-40bd73c3553f

import Definitions.hex_d9.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LowerSetTypesSpan
import Definitions.hex_af.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_SubProjectorProductMemStrict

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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G.Joints
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {κ : Type} {Λ : κ → Type} {X : Type}
  (J : JointData K V κ Λ X)
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution (lam : ∀ i, Λ i) (i : κ) :
    J.Pl ⊓ componentSum J i (lowerLabels J lam i) = Submodule.span K (J.b '' {x | J.P x i ∈ lowerLabels J lam i}) := J.low i (lowerLabels J lam i) (fun a ha => ha.1) (fun a ha c hc hca => ⟨hc, J.le_trans i c a (lam i) hca ha.2⟩)
end Formalism.MainNotions.G.ColumnFamilies
