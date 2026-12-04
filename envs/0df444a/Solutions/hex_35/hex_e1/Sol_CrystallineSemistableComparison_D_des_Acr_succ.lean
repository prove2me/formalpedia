-- Prove2me | solution 1 for CrystallineSemistableComparison.D.des_Acr_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:06:08.062347+00:00
-- url     : https://prove2.me/submissions/c0580c89-731c-4083-bbbd-8e54f6bcc655

import Mathlib
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ObFacts
import Definitions.hex_30.hex_d0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_DesUnOne
import Definitions.hex_a0.hex_a2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ResKill
import Definitions.hex_6e.hex_08.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_SemilinearOfAdditive
import Definitions.hex_5d.hex_0a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_UDAuxFil
import Definitions.hex_f6.hex_fa.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_DesAcrZero
import Theorems.hex_ea.hex_47.Thm_CrystallineSemistableComparison_D_des_span_dvd
import Theorems.hex_5c.hex_a5.Thm_CrystallineSemistableComparison_D_seq_smul
import Theorems.hex_31.hex_b2.Thm_CrystallineSemistableComparison_D_seq_nat
import Theorems.hex_4a.hex_88.Thm_CrystallineSemistableComparison_D_red_surj
import Theorems.hex_88.hex_f8.Thm_CrystallineSemistableComparison_D_des_ses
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
theorem _root_.solution (h2 : RAcrSeq l) (n : ℕ)
    (h1k : ∀ k, Des (AcrF l 1) (algebraMap (Ainf l) (Acris l) (rtW l k)))
    (hnk : ∀ k, Des (AcrF l n) (algebraMap (Ainf l) (Acris l) (rtW l k))) (k : ℕ) :
    Des (AcrF l (n + 1)) (algebraMap (Ainf l) (Acris l) (rtW l k)) := by
  obtain ⟨α, hαmk, hαe⟩ := h2 n
  let σ := algebraMap (Ainf l) (Acris l)
  have := (des_ses σ σ σ (testι l) (AcrF l 1) (AcrF l (n + 1)) (AcrF l n) (fun A => α A)
    (fun A => ((redF l (Nat.le_succ n)).app A).hom.toAddMonoidHom)
    (fun A a x => seq_smul l n A (α A) (hαmk A) a x)
    (fun A a x => ((redF l (Nat.le_succ n)).app A).hom.map_smul (σ a) x)
    (fun {A B} f x => seq_nat l n f (α A) (α B) (hαmk A) (hαmk B) x)
    (fun {A B} f x => congrArg (fun g => ModuleCat.Hom.hom g x) ((redF l (Nat.le_succ n)).naturality f))
    (fun A => (hαe A).1) (fun A => (hαe A).2)
    (fun A => red_surj l A n) (rtW l (k + 2))).1 (h1k _) (hnk _)
  exact des_span_dvd l _ _ _ (map_dvd σ (rtW_dvd l k).1) this
end CrystallineSemistableComparison.D
