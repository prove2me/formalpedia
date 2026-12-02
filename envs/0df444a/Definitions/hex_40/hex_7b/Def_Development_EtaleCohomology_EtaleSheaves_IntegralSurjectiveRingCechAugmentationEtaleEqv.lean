-- Prove2me | Definitions.hex_40.hex_7b.Def_Development_EtaleCohomology_EtaleSheaves_IntegralSurjectiveRingCechAugmentationEtaleEqv
-- name    : Development_EtaleCohomology_EtaleSheaves_IntegralSurjectiveRingCechAugmentationEtaleEqv
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-02T15:21:09.598601+00:00
-- url     : https://prove2.me/theorems/407b3601-cf67-5c58-87f9-b8160d498524
-- title:
--   Integral Surjective Ring Cech Augmentation Etale Eqv
-- statement:
--   Definitions and structural lemmas for Integral Surjective Ring Cech Augmentation Etale Eqv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IntegralSurjectiveRingCechAugmentationEtaleEqv.lean

import Definitions.hex_b1.hex_7c.Def_Development_EtaleCohomology_EtaleSheaves_CechSqPf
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.StalkCut LateralTheory.E.DescIntPf LateralTheory.E.CechSqPf
namespace LateralTheory.E.CechSqPf
def lev0Iso {C D : CommRingCat.{0}} (g : C ⟶ D) : D ≅ widePushout C (fun _ : Fin 1 => D) (fun _ => g) where
  hom := WidePushout.ι (fun _ => g) 0
  inv := WidePushout.desc g (fun _ => 𝟙 D) (fun _ => by simp)
  hom_inv_id := by apply WidePushout.ι_desc
  inv_hom_id := by
    apply WidePushout.hom_ext
    · intro j
      rw [Subsingleton.elim j 0, ← Category.assoc, WidePushout.ι_desc, Category.comp_id, Category.id_comp]
    · rw [← Category.assoc, WidePushout.head_desc, Category.comp_id]
      convert WidePushout.arrow_ι (fun _ : Fin 1 => g) (0 : Fin 1) using 1
section helpers
variable {C D : CommRingCat.{0}} (g : C ⟶ D) {J : Type} [HasWidePushout C (fun _ : J => D) (fun _ => g)]
theorem ar (j : J) : g ≫ WidePushout.ι (fun _ : J => g) j = WidePushout.head (fun _ : J => g) :=
  WidePushout.arrow_ι (arrows := fun _ : J => g) j
end helpers
abbrev up {C D : CommRingCat.{0}} (g : C ⟶ D) (k : ℕ) :
    widePushout C (fun _ : Fin (k + 1) => D) (fun _ => g) ⟶ widePushout C (fun _ : Fin (k + 2) => D) (fun _ => g) :=
  WidePushout.desc (WidePushout.head _) (fun i => WidePushout.ι (fun _ : Fin (k + 2) => g) i.castSucc)
    (fun i => ar g i.castSucc)
end LateralTheory.E.CechSqPf


