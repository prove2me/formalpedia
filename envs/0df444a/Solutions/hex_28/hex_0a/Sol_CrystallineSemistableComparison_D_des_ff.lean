-- Prove2me | solution 1 for CrystallineSemistableComparison.D.des_ff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T17:08:32.922828+00:00
-- url     : https://prove2.me/submissions/4c6f2150-b75a-4ff6-b80f-dcd57a2d5a04

import Mathlib
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ObFacts
import Definitions.hex_a0.hex_a2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ResKill
import Theorems.hex_02.hex_a1.Thm_CrystallineSemistableComparison_P_el_iso
import Theorems.hex_ef.hex_8c.Thm_CrystallineSemistableComparison_P_res_semilinear
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory TensorProduct GroundTheory.PAdicHodge CrystallineSemistableComparison.CH
universe w v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.D
namespace CrystallineSemistableComparison.D
theorem _root_.solution {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {T : Type u'} [Category.{v'} T] (j : T ⥤ C)
    {C' : Type u''} [Category.{v} C'] (G : C ⥤ C') [G.Full] [G.Faithful] (F : C' ⥤ ModuleCat.{w} R) (s : R) :
    DesJ (j ⋙ G) F s → DesJ j (G ⋙ F) s := by
  intro h A
  have hb : ∀ t, Function.Bijective ((ptsG j G A).app t) := fun t =>
    ⟨fun y y' (e : G.map y = G.map y') => G.map_injective e, fun y => ⟨G.preimage y, G.map_preimage y⟩⟩
  have := (CrystallineSemistableComparison.P.res_semilinear (elMor (ptsG j G A) ((j ⋙ G) ⋙ F)).hom (ptsAug (j ⋙ G) F (G.obj A))
    (ptsAug j (G ⋙ F) A) LinearMap.id s Function.bijective_id (CrystallineSemistableComparison.P.el_iso _ _ hb) (fun x => rfl)).1 (h (G.obj A))
  exact this
end CrystallineSemistableComparison.D
