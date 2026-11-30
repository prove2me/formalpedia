-- Prove2me | solution 1 for GlobalTheory.DefiniteAbelian.exists_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:28:21.661117+00:00
-- url     : https://prove2.me/submissions/67047ad9-02b1-44ec-84e9-b2f27a2444bf

import Mathlib
import Definitions.hex_16.hex_65.Def_Formalism_SharpRestriction_AbelianModels_AbelianLocalSystemsExist
import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_f2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DetCondIffHasMultiplicities
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_19.hex_53.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsAddEquivOfSplitTorusIso
import Definitions.hex_5f.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SubsingletonOfScalar
import Theorems.hex_c5.hex_31.Thm_GlobalTheory_DefiniteAbelian_sp_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DefiniteAbelian
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
open scoped CategoryTheory.Obj
namespace GlobalTheory.DefiniteAbelian
theorem _root_.solution {X : Scheme.{0}} {L k : Type} [Field L] [Field k] (y : Sp L ⟶ X) (t : Sp k ⟶ X)
    (h : y (IsLocalRing.closedPoint L) ⤳ t (IsLocalRing.closedPoint k)) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (i : R →+* L) (j : R →+* k) (x : Sp R ⟶ X),
      Function.Injective i ∧ spMap i ≫ x = y ∧ spMap j ≫ x = t := by
  let A := X.presheaf.stalk (t (IsLocalRing.closedPoint k))
  let g : A ⟶ CommRingCat.of L := X.presheaf.stalkSpecializes h ≫ Scheme.stalkClosedPointTo y
  let g' : A ⟶ CommRingCat.of k := Scheme.stalkClosedPointTo t
  have hg : Spec.map g ≫ X.fromSpecStalk _ = y := by
    rw [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
      Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
  have hg' : Spec.map g' ≫ X.fromSpecStalk _ = t := Scheme.Spec_stalkClosedPointTo_fromSpecStalk _
  let P : Ideal A := RingHom.ker g.hom
  have hP : P ≠ ⊤ := RingHom.ker_ne_top _
  have : Nontrivial (A ⧸ P) := Ideal.Quotient.nontrivial_iff.2 hP
  have hk : ∀ a ∈ P, g'.hom a = 0 := fun a ha => by
    by_contra h0
    exact hP (Ideal.eq_top_of_isUnit_mem _ ha (IsUnit.of_map g'.hom a (IsUnit.mk0 _ h0)))
  refine ⟨A ⧸ P, inferInstance, IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective,
    RingHom.kerLift g.hom, Ideal.Quotient.lift P g'.hom hk, spMap (Ideal.Quotient.mk P) ≫ X.fromSpecStalk _,
    RingHom.kerLift_injective _, ?_, ?_⟩
  · rw [← Category.assoc, sp_comp]; exact hg
  · rw [← Category.assoc, sp_comp]; exact hg'
end GlobalTheory.DefiniteAbelian
