-- Prove2me | solution 1 for GlobalTheory.CxCoh.AlgDict.h1_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:20:46.497145+00:00
-- url     : https://prove2.me/submissions/518c3ca1-45b4-4010-bcca-e4177c565bcc

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_70.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraCoefficientsRestrictionBijective
import Theorems.hex_47.hex_0c.Thm_GlobalTheory_CxCoh_AlgDict_singleComplex_mem_cocyclesOne_iff_algebraFunctor
import Theorems.hex_a0.hex_18.Thm_GlobalTheory_CatCoh_CoefMap_pullCohomologyOne_class
import Theorems.hex_01.hex_bc.Thm_GlobalTheory_CatCoh_H1_mk_eq_mk
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_0a.hex_c2.Thm_GlobalTheory_CatCoh_H2_mk_eq_mk
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_df.hex_8e.Thm_GlobalTheory_CechDR_Hyp1_mk_eq_mk
import Theorems.hex_3a.hex_53.Thm_GlobalTheory_CechDR_Hyp1_mk_surjective
import Theorems.hex_03.hex_88.Thm_GlobalTheory_CechDR_Hyp2_mk_eq_mk
import Theorems.hex_80.hex_54.Thm_GlobalTheory_CechDR_Hyp2_mk_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.CxCoh GlobalTheory.CatCoh
set_option autoImplicit false
open GlobalTheory GlobalTheory.CxCoh GlobalTheory.CxCoh.AlgDict
universe u
variable {R : Type} [CommRing R] {C : Type u} [Category.{0} C] (F : C ⥤ CommAlgCat.{0} R)
variable {C' : Type u} [Category.{0} C'] (G : C' ⥤ C)
namespace GlobalTheory.CxCoh.AlgDict
theorem _root_.solution (hs : Function.Surjective (CoefMap.restrict F G).pull1) :
    Function.Surjective ((Cx.single (Coef.ofAlg F)).resMap G).h1 := by
  intro c'
  obtain ⟨z', rfl⟩ := QuotientAddGroup.mk_surjective c'
  have hz' : z'.1.1 ∈ Z1 (G ⋙ F) := (singleComplex_mem_cocyclesOne_iff_algebraFunctor (G ⋙ F) z'.1).1 z'.2
  obtain ⟨c, hc⟩ := hs (H1.mk _ ⟨z'.1.1, hz'⟩)
  obtain ⟨f, rfl⟩ := H1.mk_surjective F c
  rw [CoefMap.pullCohomologyOne_class, H1.mk_eq_mk] at hc
  obtain ⟨g, hg⟩ := hc
  refine ⟨QuotientAddGroup.mk ⟨(f.1, fun _ ↦ 0), (singleComplex_mem_cocyclesOne_iff_algebraFunctor F _).2 f.2⟩, ?_⟩
  change (QuotientAddGroup.mk (((Cx.single (Coef.ofAlg F)).resMap G).z1 _) :
    ((Cx.single (Coef.ofAlg F)).res G).H1) = QuotientAddGroup.mk z'
  rw [QuotientAddGroup.eq]
  refine ⟨-g, Prod.ext ?_ (Subsingleton.elim _ _)⟩
  rw [map_neg]
  funext T T' φ
  have := congrFun (congrFun (congrFun hg T) T') φ
  change -(d0 (G ⋙ F) g T T' φ) = -(f.1 _ _ (G.map φ)) + z'.1.1 T T' φ
  rw [this]
  change -((f.1 _ _ (G.map φ)) - z'.1.1 T T' φ) = _
  abel
end GlobalTheory.CxCoh.AlgDict
