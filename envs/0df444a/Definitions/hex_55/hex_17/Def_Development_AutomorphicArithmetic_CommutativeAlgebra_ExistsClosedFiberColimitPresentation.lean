-- Prove2me | Definitions.hex_55.hex_17.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsClosedFiberColimitPresentation
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsClosedFiberColimitPresentation
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T20:49:54.938131+00:00
-- url     : https://prove2.me/theorems/551780e5-0059-5c63-94d9-79250228e728
-- title:
--   Exists Closed Fiber Colimit Presentation
-- statement:
--   Definitions and structural lemmas for Exists Closed Fiber Colimit Presentation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsClosedFiberColimitPresentation.lean

import Mathlib
import Definitions.hex_5b.hex_d8.Def_Development_EtaleCohomology_EtaleSheaves_LeafVanBStalkPf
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
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut LateralTheory.E.LeafVanBPf LateralTheory.E.LeafVanBStalkPf
namespace UpperTheory.PushoutColimitSpec
def colimOfPushout {J : Type} [SmallCategory J] {D D' : J ⥤ CommRingCat.{0}} {c : Cocone D} (hc : IsColimit c)
    (c' : Cocone D') (q : ∀ j, D.obj j ⟶ D'.obj j)
    (hq : ∀ {j j' : J} (g : j ⟶ j'), D.map g ≫ q j' = q j ≫ D'.map g) (hepi : ∀ j, Epi (q j))
    (qi : c.pt ⟶ c'.pt) (hqi : ∀ j, c.ι.app j ≫ qi = q j ≫ c'.ι.app j) (j0 : J)
    (hp : IsPushout (c.ι.app j0) (q j0) qi (c'.ι.app j0)) : IsColimit c' :=
  let f (s : Cocone D') : c.pt ⟶ s.pt := hc.desc
    ⟨s.pt, { app := fun j => q j ≫ s.ι.app j
             naturality := fun j j' g => by
               simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
               rw [← Category.assoc, hq, Category.assoc, s.w] }⟩
  have hf (s : Cocone D') (j : J) : c.ι.app j ≫ f s = q j ≫ s.ι.app j := hc.fac _ j
  { desc := fun s => hp.desc (f s) (s.ι.app j0) (hf s j0)
    fac := fun s j => by
      have := hepi j
      rw [← cancel_epi (q j), ← Category.assoc, ← hqi, Category.assoc, hp.inl_desc, hf]
    uniq := fun s m hm => by
      apply hp.hom_ext
      · rw [hp.inl_desc]
        apply hc.hom_ext
        intro j
        rw [← Category.assoc, hqi, Category.assoc, hm, hf]
      · rw [hp.inr_desc, hm] }
end UpperTheory.PushoutColimitSpec


