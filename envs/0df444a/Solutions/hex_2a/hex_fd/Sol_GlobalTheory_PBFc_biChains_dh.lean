-- Prove2me | solution 1 for GlobalTheory.PBFc.biChains_dh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T23:06:55.469571+00:00
-- url     : https://prove2.me/submissions/3d41ee6d-6b6f-4948-96b3-f69dcb91a8fb

import Mathlib
import Definitions.hex_49.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrossTZeroRight
import Definitions.hex_76.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullAwChainsBijective
import Definitions.hex_d5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveTotalOfColumns
import Definitions.hex_a7.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrossProductTwistedLeibnizRule
import Theorems.hex_01.hex_60.Thm_GlobalTheory_EZ_Cone_key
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
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.CupSpec GlobalTheory.EZ GlobalTheory.PBFc
noncomputable section
open GlobalTheory GlobalTheory.PBFc
variable {R : Type} [CommRing R]
set_option backward.isDefEq.respectTransparency false
namespace GlobalTheory.PBFc
theorem _root_.solution (X : SimplicialObject Spc) (a b : ℕ) :
    (biChainsXIso R X (a + 1) b).inv ≫ ((biChains R X).d (-((a + 1 : ℕ) : ℤ)) (-(a : ℤ))).f (-(b : ℤ)) =
      (∑ i : Fin (a + 2), (-1 : ℤ) ^ (i : ℕ) • (free R).map ((X.δ i).app (op (SimplexCategory.mk b)))) ≫
        (biChainsXIso R X a b).inv := by
  let D := (dblF R).obj ((freeBi R).obj X)
  let M := ((ComplexShape.embeddingDownNat.extendFunctor (Shv R)).mapHomologicalComplex (ComplexShape.down ℕ)).obj D
  have h1 : (biChains R X).d (-((a + 1 : ℕ) : ℤ)) (-(a : ℤ)) =
      (M.extendXIso ComplexShape.embeddingDownNat (i := a + 1) rfl).hom ≫ M.d (a + 1) a ≫
        (M.extendXIso ComplexShape.embeddingDownNat (i := a) rfl).inv :=
    HomologicalComplex.extend_d_eq M ComplexShape.embeddingDownNat rfl rfl
  have h2 : ∀ p : ℕ, (biChainsXIso R X p b).inv =
      @CategoryStruct.comp _ _ _ ((M.X p).X (-(b : ℤ))) _
        ((D.X p).extendXIso ComplexShape.embeddingDownNat (i := b) rfl).inv
        ((M.extendXIso ComplexShape.embeddingDownNat (i := p) rfl).inv.f (-(b : ℤ))) := fun p => rfl
  have h3 : (M.d (a + 1) a).f (-(b : ℤ)) = ((D.X (a+1)).extendXIso ComplexShape.embeddingDownNat (i := b) rfl).hom ≫
      (D.d (a + 1) a).f b ≫ ((D.X a).extendXIso ComplexShape.embeddingDownNat (i := b) rfl).inv :=
    HomologicalComplex.extendMap_f _ ComplexShape.embeddingDownNat (i := b) rfl
  have key : (M.extendXIso ComplexShape.embeddingDownNat (i := a + 1) rfl).inv.f (-(b : ℤ)) ≫
      (M.extendXIso ComplexShape.embeddingDownNat (i := a + 1) rfl).hom.f (-(b : ℤ)) = 𝟙 _ := by
    rw [← HomologicalComplex.comp_f, Iso.inv_hom_id, HomologicalComplex.id_f]
  rw [h1, h2, h2, HomologicalComplex.comp_f, HomologicalComplex.comp_f, Category.assoc, reassoc_of% key, h3,
    Category.assoc, Iso.inv_hom_id_assoc]
  simp only [← Category.assoc]
  congr 2
  rw [show D.d (a + 1) a = ∑ i : Fin (a + 2), (-1 : ℤ) ^ (i : ℕ) •
      (((SimplicialObject.whiskering _ _).obj (AlgebraicTopology.alternatingFaceMapComplex (Shv R))).obj ((freeBi R).obj X)).δ i
    from AlgebraicTopology.alternatingFaceMapComplex_obj_d _ a]
  rw [← HomologicalComplex.eval_map, Functor.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Functor.map_zsmul]
  rfl
end GlobalTheory.PBFc
