-- Prove2me | solution 1 for GlobalTheory.Chamber.ConstEps.epsOf_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:41:30.919545+00:00
-- url     : https://prove2.me/submissions/a7cce9d9-a234-4def-8eee-18717466919a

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
theorem _root_.solution (s : Finset (SV k)) (b : SV k → A0 k) (l : A0 k) {t : ℝ} (ht : t ≠ 0) :
    (t : ℂ) ^ s.card * epsOf s b (t • l) = epsOf s b l := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  simp only [epsOf, real_inner_smul_left]
  rw [mul_left_comm, ← prod_const, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun u _ => ?_
  push_cast
  rw [mul_left_comm Complex.I, mul_inv, ← mul_assoc, mul_inv_cancel₀ ht', one_mul]
end GlobalTheory.Chamber.ConstEps
