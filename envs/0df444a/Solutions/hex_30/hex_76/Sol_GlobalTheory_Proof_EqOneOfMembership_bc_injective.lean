-- Prove2me | solution 1 for GlobalTheory.Proof.EqOneOfMembership.bc_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T14:23:33.657115+00:00
-- url     : https://prove2.me/submissions/0f8fffea-5aea-4686-8024-2469af7f465b

import Mathlib
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_ce.hex_3f.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_TrivialColumnStabiliser
import Definitions.hex_21.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EqOneOfMembership

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.EqOneOfMembership
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.UG Formalism.MainNotions.StandardLattice GlobalTheory.IndefiniteRowSideFullHecke.TrivialColumnStabiliser
open scoped TensorProduct
namespace GlobalTheory.Proof.EqOneOfMembership
theorem _root_.solution {A B : Type} [CommRing A] [CommRing B] {k : ℕ} {φ : A →+* B}
    (hφ : Function.Injective φ) : Function.Injective (bc (n := Fin k) φ) := by
  intro a b h
  refine Units.ext (Matrix.ext fun i j => hφ ?_)
  exact congrArg (fun g : GL (Fin k) B => g.val i j) h
end GlobalTheory.Proof.EqOneOfMembership
