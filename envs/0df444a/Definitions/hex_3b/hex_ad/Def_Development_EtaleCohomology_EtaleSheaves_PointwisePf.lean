-- Prove2me | Definitions.hex_3b.hex_ad.Def_Development_EtaleCohomology_EtaleSheaves_PointwisePf
-- name    : Development_EtaleCohomology_EtaleSheaves_PointwisePf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-02T16:14:35.414194+00:00
-- url     : https://prove2.me/theorems/3bada25f-133a-5dea-af91-fe09b2e4e295
-- title:
--   Pointwise Pf
-- statement:
--   Definitions and structural lemmas for Pointwise Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PointwisePf.lean

import Definitions.hex_2c.hex_04.Def_Development_EtaleCohomology_EtaleSheaves_CokernelKilling_KillCokOf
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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut
namespace LateralTheory.E.PointwisePf
def PushColim : Prop := ∀ {D Y' O : CommRingCat.{0}} (φ' : D ⟶ Y') (o : D ⟶ O) {J : Type} [SmallCategory J] [IsFiltered J]
  (F : J ⥤ CommRingCat.{0}) (t : (Functor.const J).obj D ⟶ F) (s : F ⟶ (Functor.const J).obj O),
  IsColimit (Cocone.mk O s) → (∀ j, t.app j ≫ s.app j = o) →
  ∃ (G : J ⥤ CommRingCat.{0}) (c : Cocone G) (_ : IsColimit c) (u : ∀ j, Y' ⟶ G.obj j) (ψ : ∀ j, F.obj j ⟶ G.obj j)
    (u'' : Y' ⟶ c.pt) (φ'' : O ⟶ c.pt),
    (∀ j, IsPushout φ' (t.app j) (u j) (ψ j)) ∧ (∀ {j k : J} (f : j ⟶ k), u j ≫ G.map f = u k) ∧
    (∀ {j k : J} (f : j ⟶ k), ψ j ≫ G.map f = F.map f ≫ ψ k) ∧ (∀ j, u j ≫ c.ι.app j = u'') ∧
    (∀ j, ψ j ≫ c.ι.app j = s.app j ≫ φ'') ∧ IsPushout φ' o u'' φ''
@[simps]
def dgm {D : CommRingCat.{0}} {J : Type} [SmallCategory J] (F : J ⥤ CommRingCat.{0}) (t : (Functor.const J).obj D ⟶ F) :
    J ⥤ Under D where
  obj j := Under.mk (t.app j)
  map {j k} f := Under.homMk (F.map f) (by simpa using (t.naturality f).symm)
  map_id j := by ext; simp
  map_comp f g := by ext; simp
@[simps]
def cone {D O : CommRingCat.{0}} (o : D ⟶ O) {J : Type} [SmallCategory J] (F : J ⥤ CommRingCat.{0})
    (t : (Functor.const J).obj D ⟶ F) (s : F ⟶ (Functor.const J).obj O) (ho : ∀ j, t.app j ≫ s.app j = o) :
    Cocone (dgm F t) where
  pt := Under.mk o
  ι := { app j := Under.homMk (s.app j) (by exact ho j)
         naturality j k f := by ext1; exact (s.naturality f).trans (Category.comp_id _) }
end LateralTheory.E.PointwisePf
namespace LateralTheory.E.PointwisePf
end LateralTheory.E.PointwisePf


