-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Twist.FullRank.det_mem_of_entries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:54:34.886491+00:00
-- url     : https://prove2.me/submissions/17834fa4-aee2-4bd5-9ec1-fdb3bfab47c4

import Mathlib
import Definitions.hex_0e.hex_65.Def_Formalism_LatticeRigidity_HeightMinimum_PackingCountGeometricMean
import Definitions.hex_b8.hex_33.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_NormDetLeFactorialMulProd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Twist GlobalTheory.CompanionTheory.Twist.FullRank
variable {E : Type} [Field E] {ι : Type} [Fintype ι] {a : ℕ}
namespace GlobalTheory.CompanionTheory.Twist.FullRank
theorem _root_.solution {E : Type} [Field E] (R : Subring E) {a : ℕ}
    (B : Matrix (Fin a) (Fin a) E) (hB : ∀ r s, B r s ∈ R) : B.det ∈ R := by
  rw [det_apply']
  refine Subring.sum_mem _ fun σ _ => Subring.mul_mem _ (intCast_mem _ _) ?_
  exact Subring.prod_mem _ fun i _ => hB _ _
end GlobalTheory.CompanionTheory.Twist.FullRank
