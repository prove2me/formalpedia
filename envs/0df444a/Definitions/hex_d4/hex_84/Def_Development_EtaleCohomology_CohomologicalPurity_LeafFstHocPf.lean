-- Prove2me | Definitions.hex_d4.hex_84.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFstHocPf
-- name    : Development_EtaleCohomology_CohomologicalPurity_LeafFstHocPf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T19:33:48.933222+00:00
-- url     : https://prove2.me/theorems/d4845ee8-5ee7-5d87-a8a2-88e2016b00a3
-- title:
--   Leaf Fst Hoc Pf
-- statement:
--   Definitions and structural lemmas for Leaf Fst Hoc Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafFstHocPf.lean

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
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
open CategoryTheory Limits GlobalTheory.EtC
namespace LateralTheory.CohomologicalPurity.TubeCut
def LeafDiscPb : Prop := ∀ {A Y G : PSh} (f : A ⟶ Y) (g : G ⟶ Y),
  ∃ e : disc.obj (pullback f g) ≅ pullback (disc.map f) (disc.map g), e.hom ≫ pullback.fst _ _ = disc.map (pullback.fst f g)
def DiscreteSimplicialPresheafPreservesCoproducts : Prop := ∀ (A : Type) (X : A → PSh) (c : Cofan X), Nonempty (IsColimit c) →
  Nonempty (IsColimit (Cofan.mk (disc.obj c.pt) fun a => disc.map (c.inj a)))
def LeafUnivSum : Prop := ∀ (A : Type) (X : A → PSh) (c : Cofan X), Nonempty (IsColimit c) → ∀ {Y G : PSh} (f : c.pt ⟶ Y)
  (g : G ⟶ Y), Nonempty (IsColimit (Cofan.mk (pullback f g)
    fun a => pullback.map (c.inj a ≫ f) g f g (c.inj a) (𝟙 G) (𝟙 Y) (by simp) (by simp)))
instance discPres (n : SimplexCategoryᵒᵖ) {K : Type} [SmallCategory K] (G : K ⥤ PSh) :
    PreservesLimit G (disc ⋙ (evaluation _ _).obj n) :=
  preservesLimit_of_natIso G (NatIso.ofComponents (fun X => Iso.refl X) (fun _ => rfl) : 𝟭 PSh ≅ disc ⋙ (evaluation _ _).obj n)
instance discPresC (n : SimplexCategoryᵒᵖ) {K : Type} [SmallCategory K] (G : K ⥤ PSh) :
    PreservesColimit G (disc ⋙ (evaluation _ _).obj n) :=
  preservesColimit_of_natIso G (NatIso.ofComponents (fun X => Iso.refl X) (fun _ => rfl) : 𝟭 PSh ≅ disc ⋙ (evaluation _ _).obj n)
instance {K : Type} [SmallCategory K] (G : K ⥤ PSh) : PreservesLimit G disc := preservesLimit_of_evaluation _ _ fun _ => inferInstance
instance {K : Type} [SmallCategory K] (G : K ⥤ PSh) : PreservesColimit G disc := preservesColimit_of_evaluation _ _ fun _ => inferInstance
end LateralTheory.CohomologicalPurity.TubeCut


