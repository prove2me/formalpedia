-- Prove2me | solution 1 for CrystallineSemistableComparison.D.d_ptsAug
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T17:08:31.227159+00:00
-- url     : https://prove2.me/submissions/cd4383b5-b2ec-4311-884e-54750e5eaff7

import Mathlib
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ObFacts
import Definitions.hex_a0.hex_a2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ResKill
import Theorems.hex_35.hex_3f.Thm_GlobalTheory_CompanionTheory_GrpMain_Res_congr
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_PAdicHodge_IsAdicSum_congr
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap



set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory TensorProduct GroundTheory.PAdicHodge CrystallineSemistableComparison.CH
universe w v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.D
universe w₁
variable {R : Type} [CommRing R]
namespace CrystallineSemistableComparison.D
theorem _root_.solution {C : Type u} [Category.{v} C] {T : Type u'} [Category.{v'} T] (j : T ⥤ C)
    (F : C ⥤ ModuleCat.{w} R) (A : C) (x : F.obj A) : d (elF (pts j A) (j ⋙ F)) 0 (ptsAug j F A x) = 0 := by
  funext s
  have key : ∀ i : Fin 2, ((elF (pts j A) (j ⋙ F)).map (GlobalTheory.CatH.toLast i s)).hom (ptsAug j F A x (GlobalTheory.CatH.face i s)) =
      (F.map (s.obj (Fin.last 1)).2).hom x := by
    intro i
    change (F.map ((GlobalTheory.CatH.face i s).obj (Fin.last 0)).2 ≫ F.map (j.map (GlobalTheory.CatH.toLast i s).1)).hom x = _
    rw [← F.map_comp]
    congr 3
    exact (GlobalTheory.CatH.toLast i s).2
  change ∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • ((elF (pts j A) (j ⋙ F)).map (GlobalTheory.CatH.toLast i s)).hom
    (ptsAug j F A x (GlobalTheory.CatH.face i s)) = 0
  rw [Fin.sum_univ_two, key, key]
  simp
end CrystallineSemistableComparison.D
