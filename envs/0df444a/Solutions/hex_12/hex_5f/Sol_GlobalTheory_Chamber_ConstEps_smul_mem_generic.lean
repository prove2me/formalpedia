-- Prove2me | solution 1 for GlobalTheory.Chamber.ConstEps.smul_mem_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:41:40.65499+00:00
-- url     : https://prove2.me/submissions/cb07bdc8-1dba-4193-b515-d2119cf75e41

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_39.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsOfCZero
import Definitions.hex_95.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ResidueSumHyperplaneZeroStatement
import Definitions.hex_96.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootsWeightsPairwiseIndependentStatement
import Definitions.hex_29.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicResidueSumZeroStatement
import Definitions.hex_b6.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsilonSumLeviZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset GlobalTheory.Chamber Filter Topology
open scoped InnerProductSpace ContDiff Classical
open GlobalTheory GlobalTheory.Chamber GlobalTheory.Chamber.ConstEps
variable {k : ℕ}
namespace GlobalTheory.Chamber.ConstEps
theorem _root_.solution {l : A0 k} (hl : l ∈ generic k) {t : ℝ} (ht : t ≠ 0) : t • l ∈ generic k :=
  fun P hP Q hQ u hu => by
    rw [real_inner_smul_left]
    exact mul_ne_zero ht (hl P hP Q hQ u hu)
end GlobalTheory.Chamber.ConstEps
