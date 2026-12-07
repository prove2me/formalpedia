-- Prove2me | solution 1 for GlobalTheory.UnramifiedHomBound.l_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:56:59.733676+00:00
-- url     : https://prove2.me/submissions/584573de-be6d-416d-9fcb-1e8f016c4c59

import Mathlib
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_b8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedGaloisHomsBoundedClassNumberOfArtinRecStatement
import Definitions.hex_a5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedHomsBoundedByClassNumberOfArtin
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory GlobalTheory.UnramifiedHomBound
namespace GlobalTheory.UnramifiedHomBound
theorem _root_.solution (D : D7) (i : D.nd.Loc) : ((D.nd.l i : ℕ) : D.nd.O i) ≠ 0 := by
  have : CharZero (FractionRing (D.nd.O i)) :=
    charZero_of_injective_ringHom (D.nd.embK i).injective
  intro h
  have h2 := congrArg (algebraMap (D.nd.O i) (FractionRing (D.nd.O i))) h
  rw [map_natCast, map_zero] at h2
  exact (Fact.out : (D.nd.l i).Prime).ne_zero (Nat.cast_eq_zero.1 h2)
end GlobalTheory.UnramifiedHomBound
