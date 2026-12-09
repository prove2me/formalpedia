-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.ConcN.irreducible_of_share
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-09T18:42:00.083846+00:00
-- url     : https://prove2.me/submissions/7a803bdf-caf6-4068-bbf8-36430794c038

import Definitions.hex_f8.hex_e3.Def_Formalism_LocalToGlobal_GlobalTheory_IrreducibleOfCountSizes
import Definitions.hex_95.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_DominantNumbersEighthOfSharp
import Definitions.hex_b9.hex_dd.Def_Formalism_LocalToGlobal_GlobalTheory_ConcNP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ConcN
open Formalism Formalism.LFunctionChainParameters Formalism.L2.Col Formalism.L2.GlobalTheoryTheory.FamCol
namespace Formalism.L2.GlobalTheoryTheory.ConcN
theorem _root_.solution : IrreducibleOfShare := by
  intro K _ _ _ I C R x ε εC W₁ W₂ hS hN
  unfold ShareAt at hS
  unfold IrrAt
  have hcard : (Fintype.card (R.κ ⊕ R.κ₁) : ℝ) = Fintype.card R.κ + Fintype.card R.κ₁ := by
    rw [Fintype.card_sum]; push_cast; ring
  have hle := le_trans hS hN
  rcases (Nat.cast_nonneg (Fintype.card (R.κ ⊕ R.κ₁)) : (0 : ℝ) ≤ _).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    exact Nat.cast_nonneg _
  · have hb := (div_le_iff₀ hpos).mp hle
    nlinarith [hb, hcard]
end Formalism.L2.GlobalTheoryTheory.ConcN
