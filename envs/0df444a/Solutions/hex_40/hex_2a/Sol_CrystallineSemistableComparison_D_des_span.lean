-- Prove2me | solution 1 for CrystallineSemistableComparison.D.des_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T17:37:25.344397+00:00
-- url     : https://prove2.me/submissions/9038f4a7-d7f0-4395-8764-4b9ba6c7ec11

import Mathlib
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ObFacts
import Definitions.hex_a0.hex_a2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ResKill
import Theorems.hex_07.hex_98.Thm_CrystallineSemistableComparison_D_res_add
import Theorems.hex_34.hex_ef.Thm_CrystallineSemistableComparison_D_res_mul
import Theorems.hex_b3.hex_a1.Thm_CrystallineSemistableComparison_D_res_kill
import Theorems.hex_34.hex_11.Thm_CrystallineSemistableComparison_D_d_ptsAug
import Theorems.hex_09.hex_45.Thm_GroundTheory_PAdicHodge_IsAdicSum_add
import Theorems.hex_e4.hex_18.Thm_GroundTheory_PAdicHodge_IsAdicSum_mem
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
theorem _root_.solution {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {T : Type u'} [Category.{v'} T] (j : T ⥤ C) (F : C ⥤ ModuleCat.{w} R) (S : Set R)
    (h : ∀ a ∈ S, DesJ j F a ∨ ∀ (A : C) (x : F.obj A), a • x = 0) : ∀ s ∈ Ideal.span S, DesJ j F s := by
  have kill : ∀ a : R, (∀ (A : C) (x : F.obj A), a • x = 0) → DesJ j F a := fun a ha A =>
    res_kill a (d_ptsAug j F A) (ha A) fun n y => by funext s; exact ha _ (y s)
  intro s hs
  induction hs using Submodule.span_induction with
  | mem a ha => exact (h a ha).elim id (kill a)
  | zero => exact kill 0 fun _ x => zero_smul R x
  | add a b _ _ ha hb => exact fun A => res_add (ha A) (hb A)
  | smul r a _ ha => exact fun A => res_mul r (ha A)
end CrystallineSemistableComparison.D
