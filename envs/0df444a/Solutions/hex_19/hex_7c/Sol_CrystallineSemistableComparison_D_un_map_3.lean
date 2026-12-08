-- Prove2me | solution 3 for CrystallineSemistableComparison.D.un_map
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:04:29.009123+00:00
-- url     : https://prove2.me/submissions/cdc84088-3ffc-4910-bd86-5a08400dee5d

import Mathlib
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ObFacts
import Definitions.hex_1f.hex_2b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_SmulMemFiltrationGraded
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
open CrystallineSemistableComparison CrystallineSemistableComparison.D
open PAlg
variable {l : ℕ} [Fact l.Prime]
theorem solution {A B : PAlg l} (f : A ⟶ B) (n : ℕ) (x : A.W) :
    ((UnF l n).map f).hom (Ideal.Quotient.mk _ (A.th x)) = Ideal.Quotient.mk _ (B.th (mapW f x)) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold UnF; try unfold map; try unfold Ideal.Quotient.mk; first | rfl | omega | ring | norm_num | simp_all | grind)
