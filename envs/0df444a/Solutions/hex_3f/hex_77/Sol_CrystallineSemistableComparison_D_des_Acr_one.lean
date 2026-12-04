-- Prove2me | solution 1 for CrystallineSemistableComparison.D.des_Acr_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T19:57:49.713759+00:00
-- url     : https://prove2.me/submissions/3e8cf80d-8479-4903-91a5-bd783e514552

import Mathlib
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ObFacts
import Definitions.hex_30.hex_d0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_DesUnOne
import Definitions.hex_a0.hex_a2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ResKill
import Definitions.hex_6e.hex_08.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_SemilinearOfAdditive
import Definitions.hex_5d.hex_0a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_UDAuxFil
import Definitions.hex_f6.hex_fa.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_DesAcrZero
import Theorems.hex_b0.hex_cb.Thm_CrystallineSemistableComparison_D_des_semi
import Theorems.hex_53.hex_27.Thm_CrystallineSemistableComparison_D_des_tens
import Theorems.hex_84.hex_b5.Thm_CrystallineSemistableComparison_D_rtW_dvd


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
variable (l : ℕ) [Fact l.Prime]
namespace CrystallineSemistableComparison.D
theorem _root_.solution (h : ObFacts l) (h1 : RAcr1 l) (k : ℕ) :
    Des (AcrF l 1) (algebraMap (Ainf l) (Acris l) (rtW l k)) := by
  obtain ⟨N, _, _, M, τ, hN, hτ, hn⟩ := h1
  have h0 := des_tens l h N M hN k
  let σ : Ainf l →+* Ob l := WittVector.constantCoeff
  have e1 : Des (toPf l ⋙ tensF l (Ob l) N ⋙ ModuleCat.restrictScalars σ) (rtW l k) := by
    refine (des_semi σ (testι l) (toPf l ⋙ tensF l (Ob l) N ⋙ ModuleCat.restrictScalars σ) (toPf l ⋙ tensF l (Ob l) N)
      (fun A => AddMonoidHom.id _) (fun A a x => rfl) (fun A => Function.bijective_id) (fun f x => rfl) (rtW l k)).2 ?_
    have hc : σ (rtW l k) = rt l k := (rtW_dvd l k).2
    rw [hc]; exact h0
  refine (des_semi (algebraMap (Ainf l) (Acris l)) (testι l) (toPf l ⋙ tensF l (Ob l) N ⋙ ModuleCat.restrictScalars σ)
    (AcrF l 1) (fun A => (τ A).toAddMonoidHom) (fun A a x => ?_) (fun A => (τ A).bijective) (fun f x => hn _ _ f x) (rtW l k)).1 e1
  refine (hτ A a x).trans ?_
  change _ = A.cris 1 (algebraMap (Ainf l) (Acris l) a) * τ A x
  rw [A.cris_algebraMap]; rfl
end CrystallineSemistableComparison.D
