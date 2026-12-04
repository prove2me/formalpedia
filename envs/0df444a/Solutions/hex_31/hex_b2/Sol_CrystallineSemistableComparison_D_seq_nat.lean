-- Prove2me | solution 1 for CrystallineSemistableComparison.D.seq_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T19:58:13.800794+00:00
-- url     : https://prove2.me/submissions/603571be-8765-4341-b700-069a928c093d

import Mathlib
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ObFacts
import Definitions.hex_30.hex_d0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_DesUnOne
import Definitions.hex_a0.hex_a2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ResKill
import Definitions.hex_6e.hex_08.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_SemilinearOfAdditive
import Definitions.hex_5d.hex_0a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_UDAuxFil
import Definitions.hex_f6.hex_fa.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_DesAcrZero
import Theorems.hex_93.hex_e9.Thm_CrystallineSemistableComparison_D_mkAcr_surj
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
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
variable (l : ℕ) [Fact l.Prime]
namespace CrystallineSemistableComparison.D
theorem _root_.solution (n : ℕ) {A B : PAlg l} (f : A ⟶ B) (α : A.Acr 1 →+ A.Acr (n + 1)) (α' : B.Acr 1 →+ B.Acr (n + 1))
    (hmk : ∀ y : A.Acr0, α (A.mkAcr 1 y) = A.mkAcr (n + 1) ((l : A.Acr0) ^ n * y))
    (hmk' : ∀ y : B.Acr0, α' (B.mkAcr 1 y) = B.mkAcr (n + 1) ((l : B.Acr0) ^ n * y)) (x : A.Acr 1) :
    α' (PAlg.mapAcr f 1 x) = PAlg.mapAcr f (n + 1) (α x) := by
  obtain ⟨y, rfl⟩ := mkAcr_surj l A 1 x
  change α' ((PAlg.pdOk_hom f).acr 1 (A.mkAcr 1 y)) = (PAlg.pdOk_hom f).acr (n + 1) (α (A.mkAcr 1 y))
  rw [hmk, PAlg.PdOk.acr_mk, PAlg.PdOk.acr_mk, hmk']
  simp only [map_mul, map_pow, map_natCast]
end CrystallineSemistableComparison.D
