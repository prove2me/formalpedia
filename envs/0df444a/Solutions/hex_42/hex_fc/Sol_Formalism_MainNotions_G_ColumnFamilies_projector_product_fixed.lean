-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.projector_product_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:11:45.320998+00:00
-- url     : https://prove2.me/submissions/51f0eac1-a18f-41c2-b465-5e1389e4d03c

import Definitions.hex_d9.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LowerSetTypesSpan
import Definitions.hex_af.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_SubProjectorProductMemStrict
import Theorems.hex_af.hex_62.Thm_Formalism_MainNotions_G_ColumnFamilies_projector_product_cons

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
theorem _root_.solution (lam : ∀ i, Λ i) (l : List κ) (x : V) (hx : ∀ i, x ∈ J.W i (lam i)) :
    projectorProduct J lam l x = x := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [projector_product_cons, ih]
    exact (J.sys i).id_on _ x (hx i)
end Formalism.MainNotions.G.ColumnFamilies
