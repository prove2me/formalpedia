-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DiracK.cas_p_add_k
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:07:00.719146+00:00
-- url     : https://prove2.me/submissions/c6224271-2fef-4962-8c70-0002c78fdaaa

import Mathlib
import Definitions.hex_08.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LftMulRgt
import Definitions.hex_0a.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CliffordHighestWeightVector

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DiracK
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
variable {n : ℕ} {R : Type} [Ring R]
namespace GlobalTheory.CompanionTheory.DiracK
theorem _root_.solution (E1 E2 : Fin n → Fin n → R) :
    (∑ a, ∑ b, (E1 a b - E2 a b) * (E1 b a - E2 b a)) + Formalism.REAL.Cas (fun a b => E1 a b + E2 a b) =
      2 * Formalism.REAL.Cas E1 + 2 * Formalism.REAL.Cas E2 := by
  unfold Formalism.REAL.Cas
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  noncomm_ring
end GlobalTheory.CompanionTheory.DiracK
