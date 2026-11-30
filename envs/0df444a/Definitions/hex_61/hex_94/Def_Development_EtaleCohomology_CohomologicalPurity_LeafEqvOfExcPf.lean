-- Prove2me | Definitions.hex_61.hex_94.Def_Development_EtaleCohomology_CohomologicalPurity_LeafEqvOfExcPf
-- name    : Development_EtaleCohomology_CohomologicalPurity_LeafEqvOfExcPf
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T19:37:55.509984+00:00
-- url     : https://prove2.me/theorems/6194fe48-98a1-5c45-87d4-8939ae3658cc
-- title:
--   Leaf Eqv Of Exc Pf
-- statement:
--   Definitions and structural lemmas for Leaf Eqv Of Exc Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafEqvOfExcPf.lean

import Definitions.hex_98.hex_c8.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcLevelPf
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
noncomputable section
open CategoryTheory Limits GlobalTheory.EtC AlgebraicGeometry CochainComplex.HomComplex
namespace LateralTheory.CohomologicalPurity.EquivalenceOfExcision
variable (R : Type) [CommRing R]
instance i1 : PreservesColimitsOfShape WalkingSpan (ModuleCat.free (ULift.{1, 0} R)) :=
  haveI := (ModuleCat.adj (ULift.{1, 0} R)).leftAdjoint_preservesColimits; inferInstance
instance i2 : PreservesColimitsOfShape WalkingSpan (free R) := by
  unfold free freeP; infer_instance
instance i3 : PreservesColimitsOfShape WalkingSpan (chainsN R) := by
  apply HomologicalComplex.preservesColimitsOfShape_of_eval
  intro n
  have e : chainsN R ⋙ HomologicalComplex.eval _ _ n ≅
      (evaluation SimplexCategoryᵒᵖ PSh).obj (Opposite.op (SimplexCategory.mk n)) ⋙ free R :=
    NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl)
  exact preservesColimitsOfShape_of_natIso e.symm
instance i4 : PreservesColimitsOfShape WalkingSpan (ComplexShape.embeddingDownNat.extendFunctor (Shv R)) := by
  apply HomologicalComplex.preservesColimitsOfShape_of_eval
  intro m
  by_cases hm : ∃ k, ComplexShape.embeddingDownNat.f k = m
  · obtain ⟨k, hk⟩ := hm
    have e : ComplexShape.embeddingDownNat.extendFunctor (Shv R) ⋙ HomologicalComplex.eval _ _ m ≅
        HomologicalComplex.eval _ _ k :=
      NatIso.ofComponents (fun K => K.extendXIso _ hk) (by
        intro K L φ
        change (HomologicalComplex.extendMap φ _).f m ≫ (L.extendXIso _ hk).hom = (K.extendXIso _ hk).hom ≫ φ.f k
        rw [HomologicalComplex.extendMap_f φ _ hk]; simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])
    exact preservesColimitsOfShape_of_natIso e.symm
  · push Not at hm
    have hz : ∀ K : ChainComplex (Shv R) ℕ,
        IsZero ((ComplexShape.embeddingDownNat.extendFunctor (Shv R) ⋙ HomologicalComplex.eval _ _ m).obj K) :=
      fun K => K.isZero_extend_X _ m hm
    exact ⟨fun {K} => ⟨fun {c} _ => ⟨{
      desc := fun s => (hz _).to_ s.pt
      fac := fun s j => (hz _).eq_of_src _ _
      uniq := fun s _ _ => (hz _).eq_of_src _ _ }⟩⟩⟩
instance i5 : PreservesColimitsOfShape WalkingSpan (chains R) := by
  unfold chains; infer_instance
section
variable {P' P : Arrow Spc} (φ : P' ⟶ P)
open LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
abbrev jj : P.right ⟶ MM φ := pushout.inr _ _
abbrev ii : P'.right ⟶ MM φ := pushout.inl _ _
def rr : MM φ ⟶ P.right := pushout.desc φ.right (𝟙 _) (by simp)
def hh : dbl P' ⟶ MM φ := pushout.desc (ii φ) (φ.right ≫ jj φ) (by
  exact (pushout.condition).trans (Category.assoc _ _ _))
abbrev Jr : Arrow Spc := Arrow.mk (jj φ)
def ss : dbl (Jr φ) ⟶ MM φ := pushout.desc (𝟙 _) (rr φ ≫ jj φ) (by
  change jj φ ≫ 𝟙 _ = jj φ ≫ rr φ ≫ jj φ
  rw [← Category.assoc, show jj φ ≫ rr φ = 𝟙 _ from pushout.inr_desc _ _ _]; simp)
end
end LateralTheory.CohomologicalPurity.EquivalenceOfExcision
namespace LateralTheory.CohomologicalPurity.TubeCut
open LateralTheory.CohomologicalPurity.EquivalenceOfExcision
end LateralTheory.CohomologicalPurity.TubeCut


