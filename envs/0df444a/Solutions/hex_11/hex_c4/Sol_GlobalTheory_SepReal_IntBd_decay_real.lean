-- Prove2me | solution 1 for GlobalTheory.SepReal.IntBd.decay_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:13:57.721963+00:00
-- url     : https://prove2.me/submissions/36150b29-74d1-4860-b921-1cb07963426c

import Mathlib
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_0d.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TranslateCoefficientIntegralBoundsOfUnitaryLaws
import Theorems.hex_f4.hex_d9.Thm_GlobalTheory_SepReal_IntBd_rpow_neg_anti

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory.SepReal
open GlobalTheory GlobalTheory.SepReal GlobalTheory.SepReal.IntBd
variable {m : ℕ} {ε : Fin m → Bool}
namespace GlobalTheory.SepReal.IntBd
theorem _root_.solution {a y G k k2 : ℝ} (ha : 0 < a) (hy : 0 < y) (hG : 0 < G) (hya : y ≤ G ^ 2 * a) (hk : 0 ≤ k)
    (hk2 : k2 = 2 * k) : a ^ (-k) ≤ G ^ k2 * y ^ (-k) := by
  have hyG : y / G ^ 2 ≤ a := by rw [div_le_iff₀ (by positivity)]; linarith [mul_comm (G ^ 2) a]
  calc a ^ (-k) ≤ (y / G ^ 2) ^ (-k) := rpow_neg_anti (by positivity) hyG hk
    _ = (G ^ 2) ^ k * y ^ (-k) := by
      rw [div_eq_mul_inv, Real.mul_rpow hy.le (by positivity), Real.inv_rpow (by positivity),
        Real.rpow_neg (by positivity) (x := G ^ 2), inv_inv, mul_comm]
    _ = G ^ k2 * y ^ (-k) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hG.le, hk2]
end GlobalTheory.SepReal.IntBd
