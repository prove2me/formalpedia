-- Prove2me | solution 1 for P2M_GlobalTheory_FrobDescent__root_sub_pow_ef31b1714d23
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:30:18.044482+00:00
-- url     : https://prove2.me/submissions/a5e2cfea-c204-4a70-af31-25830ba0af0d

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff
import Definitions.hex_fa.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RootEqOfNormLt
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTopOfSpanImage
import Definitions.hex_aa.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicLevelSubgroupMemWachSubgroups
import Definitions.hex_8d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InclWFrobIter
import Definitions.hex_60.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfFrobeniusEquationCyclotomicFixed
import Theorems.hex_84.hex_3f.Thm_P2M_GlobalTheory_FrobDescent__root_pow_acb1d9ad208b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Decompl
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FrobDescent
open GlobalTheory.Cyc
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P)
namespace GlobalTheory.FrobDescent
theorem _root_.solution (j : ℕ) : (AI.εroot j - 1) ^ l ^ j = AI.ε - 1 := by
  rw [sub_pow_char_pow, εroot_pow, one_pow]
end GlobalTheory.FrobDescent
