-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.brk_hat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:38:38.088055+00:00
-- url     : https://prove2.me/submissions/43e89e64-d8b9-44fd-a752-9878ce3c3eac

import Definitions.hex_dc.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_NkExponent
import Definitions.hex_a9.hex_da.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreesLargeBeyond
import Definitions.hex_7d.hex_e6.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Bracket

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (m : ℕ) (η δ a : ℝ) (hη0 : 0 ≤ η) (hδη : δ ≤ η) (hδ0 : 0 ≤ δ) (hA0 : 0 ≤ a)
    (hm : (m : ℝ) ≤ η * a) : (a + m) * (1 + δ) ≤ Real.exp (2 * η) * a := by
  have h1 : 1 + η ≤ Real.exp η := by linarith [Real.add_one_le_exp η]
  have h2 : (1 + η) ^ 2 ≤ Real.exp (2 * η) := by
    rw [show 2 * η = η + η by ring, Real.exp_add, ← sq]
    exact pow_le_pow_left₀ (by linarith) h1 2
  calc (a + m) * (1 + δ) ≤ (a + η * a) * (1 + η) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by nlinarith)
    _ = a * (1 + η) ^ 2 := by ring
    _ ≤ a * Real.exp (2 * η) := mul_le_mul_of_nonneg_left h2 hA0
    _ = Real.exp (2 * η) * a := by ring
end Formalism.MainNotions.ColumnSystems.Pf
