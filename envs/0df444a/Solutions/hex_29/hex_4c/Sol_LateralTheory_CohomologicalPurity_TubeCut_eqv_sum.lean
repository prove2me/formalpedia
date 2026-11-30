-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.eqv_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:38:55.036286+00:00
-- url     : https://prove2.me/submissions/688eea43-9304-46aa-9c45-74eb18497660

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_d4.hex_84.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFstHocPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
namespace LateralTheory.CohomologicalPurity.TubeCut
theorem _root_.solution (hS : LeafSum) {R : Type} [CommRing R] (F : Shv R) {A : Type} {E' E : A → Spc} (c' : Cofan E')
    (c : Cofan E) (h' : Nonempty (IsColimit c')) (h : Nonempty (IsColimit c)) (f : c'.pt ⟶ c.pt)
    (fa : ∀ a, E' a ⟶ E a) (hf : ∀ a, c'.inj a ≫ f = fa a ≫ c.inj a) (he : ∀ a, Eqv R (fa a) F) : Eqv R f F := fun n => by
  have k : (fun x a => pull R (c'.inj a) F n x) ∘ pull R f F n =
      (fun (y : ∀ a, H R (E a) F n) a => pull R (fa a) F n (y a)) ∘ (fun x a => pull R (c.inj a) F n x) := by
    funext x a
    simp only [Function.comp]
    rw [← pull_comp, ← pull_comp, hf]
  have bp : Function.Bijective (fun (y : ∀ a, H R (E a) F n) a => pull R (fa a) F n (y a)) :=
    ⟨fun y z e => funext fun a => (he a n).1 (congrFun e a),
     fun w => ⟨fun a => ((he a n).2 (w a)).choose, funext fun a => ((he a n).2 (w a)).choose_spec⟩⟩
  have b2 := bp.comp (hS R F A E c h n)
  rw [← k] at b2
  exact (Function.Bijective.of_comp_iff' (hS R F A E' c' h' n) _).1 b2
end LateralTheory.CohomologicalPurity.TubeCut
