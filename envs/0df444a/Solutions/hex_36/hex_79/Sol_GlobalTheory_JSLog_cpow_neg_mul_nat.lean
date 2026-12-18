-- Prove2me | solution 1 for GlobalTheory.JSLog.cpow_neg_mul_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T01:41:19.733499+00:00
-- url     : https://prove2.me/submissions/969c5419-59be-45f2-a8fc-71bcf33fb01b

import Mathlib
import Definitions.hex_41.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaxLocLConjBound
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_5b.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankinSelbergPartialLPoleAtOneConjStatement
import Definitions.hex_46.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalRankinSelbergLogarithmFormula

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Complex ComplexConjugate NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.JSW
open GlobalTheory GlobalTheory.JSLog
namespace GlobalTheory.JSLog
theorem _root_.solution (q : ℕ) (s : ℂ) (n : ℕ) : (q : ℂ) ^ (-((n : ℂ) * s)) = ((q : ℂ) ^ (-s)) ^ n := by
  rw [← Complex.cpow_nat_mul, neg_mul_eq_mul_neg]
end GlobalTheory.JSLog
