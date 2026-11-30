-- Prove2me | solution 1 for GlobalTheory.EigenSubEval.evalVec_rsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:46:13.022806+00:00
-- url     : https://prove2.me/submissions/cc053867-199a-471b-a347-5cbb93f6aebb

import Mathlib
import Definitions.hex_54.hex_27.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuotientEigenDifference
import Definitions.hex_7d.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_MultiplicationKernelIdentity
import Definitions.hex_c6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemAddValuationIntegerRingNormalizedIff
import Definitions.hex_1b.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenSublatticeFreeLatticeIffEval

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal
open GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity GlobalTheory.HerbrandBridge
open GlobalTheory GlobalTheory.EigenSubEval
variable {C : Type} [Field C] {w : Valuation C ℝ≥0} {v : AddValuation C (WithTop ℝ)}
  {S : Type} [Fintype S] [DecidableEq S]
namespace GlobalTheory.EigenSubEval
theorem _root_.solution (b : S → Int0 v) (N : ℕ) (r : RS b) (z : Fin N → RS b) (s : S) (i : Fin N) :
    evalVec b N (r • z) s i = ((ev b s r : Int0 v) : C) * evalVec b N z s i := by
  simp only [evalVec, Pi.smul_apply, smul_eq_mul, map_mul, Subring.coe_mul]
end GlobalTheory.EigenSubEval
