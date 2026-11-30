-- Prove2me | solution 1 for LateralTheory.E.H0Kernel.locally_factors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:21:52.985931+00:00
-- url     : https://prove2.me/submissions/d7a5d9fd-e03c-404d-b3c3-0b672d6e7830

import Mathlib
import Definitions.hex_92.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_BoundaryKernel_Formal
import Theorems.hex_ea.hex_d5.Thm_LateralTheory_E_H0Kernel_gen_map
import Theorems.hex_a5.hex_2a.Thm_LateralTheory_E_H0Kernel_map_gen
import Theorems.hex_10.hex_0c.Thm_LateralTheory_E_H0Kernel_freePresheaf_hom_ext
import Theorems.hex_ad.hex_8c.Thm_LateralTheory_E_H0Kernel_freePresheaf_exists_desc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite
open LateralTheory LateralTheory.E LateralTheory.E.H0Kernel
universe w v u
variable {S : Type u} [Category.{0} S] (J : GrothendieckTopology S) (R : Type 1) [Ring R]
namespace LateralTheory.E.H0Kernel
theorem _root_.solution [HasWeakSheafify J (ModuleCat.{1} R)] {U : S} {T : Sheaf J (ModuleCat.{1} R)}
    (e : T ⟶ (presheafToSheaf J _).obj ((FP R).obj U)) [he : Sheaf.IsLocallySurjective e] :
    ∃ Z ∈ J U, ∀ (U' : S) (a : U' ⟶ U), Z a → ∃ c : (presheafToSheaf J _).obj ((FP R).obj U') ⟶ T,
      (presheafToSheaf J _).map ((FP R).map a) = c ≫ e := by
  refine ⟨_, Presheaf.imageSieve_mem J e.hom ((toSheafify J ((FP R).obj U)).app (op U) (gen (𝟙 U))), ?_⟩
  rintro U' a ⟨t, ht⟩
  obtain ⟨f, hf⟩ := freePresheaf_exists_desc t
  refine ⟨⟨sheafifyLift J f T.property⟩, ?_⟩
  apply Sheaf.hom_ext
  apply sheafify_hom_ext J _ _ ((presheafToSheaf J _).obj ((FP R).obj U)).property
  change toSheafify J _ ≫ sheafifyMap J _ = toSheafify J _ ≫ sheafifyLift J f T.property ≫ e.hom
  rw [← toSheafify_naturality, toSheafify_sheafifyLift_assoc]
  apply freePresheaf_hom_ext
  change (toSheafify J ((FP R).obj U)).app (op U') (((FP R).map a).app (op U') (gen (𝟙 U'))) =
    e.hom.app (op U') (f.app (op U') (gen (𝟙 U')))
  rw [hf, map_gen]
  erw [ht]
  have hb : gen (R := R) (𝟙 U' ≫ a) = ((FP R).obj U).map a.op (gen (𝟙 U)) := by
    rw [gen_map, Category.comp_id, Category.id_comp]
  rw [hb, NatTrans.naturality_apply]
end LateralTheory.E.H0Kernel
