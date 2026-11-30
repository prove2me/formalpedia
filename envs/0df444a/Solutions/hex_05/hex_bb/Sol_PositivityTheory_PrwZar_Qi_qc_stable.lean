-- Prove2me | solution 1 for PositivityTheory.PrwZar.Qi.qc_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T11:28:58.185997+00:00
-- url     : https://prove2.me/submissions/d6929509-be60-4439-a7e3-cbd9e4435cde

import Mathlib
import Definitions.hex_c4.hex_eb.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_QiCoreDefs
import Definitions.hex_72.hex_7d.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_QiCartier

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open TensorProduct
open PositivityTheory PositivityTheory.PrwZar PositivityTheory.PrwZar.Qi
variable {K H : Type} [Field K] [CommRing H] [Algebra K H]
namespace PositivityTheory.PrwZar.Qi
theorem _root_.solution [FiniteDimensional K H] (I : Ideal H) : ∃ k : ℕ, ∀ j, k ≤ j → I ^ j = I ^ k := by
  haveI : IsArtinianRing H := IsArtinianRing.of_finite K H
  let f : ℕ →o (Ideal H)ᵒᵈ := ⟨fun n => OrderDual.toDual (I ^ n), fun _ _ hab => Ideal.pow_le_pow_right hab⟩
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes f
  exact ⟨n, fun j hj => congrArg OrderDual.ofDual (hn j hj).symm⟩
end PositivityTheory.PrwZar.Qi
