-- Prove2me | solution 1 for Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria.linearFactorPowMemSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:48:17.384554+00:00
-- url     : https://prove2.me/submissions/de60d2f8-78e2-4a32-8ec4-bccf8782e0ab

import Definitions.hex_bf.hex_3a.Def_Formalism_EisensteinCokernelLengths_ExponentChainBound
import Definitions.hex_eb.hex_81.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_DistinguishedPowMemSpanOfTrichotomy
import Theorems.hex_14.hex_4d.Thm_Formalism_ZetaNonvanishing_ZetaNonvanishingCriteria_rel_key
import Theorems.hex_cc.hex_06.Thm_Formalism_ZetaNonvanishing_ZetaNonvanishingCriteria_rel_ceil_le
import Theorems.hex_5e.hex_1a.Thm_Formalism_ZetaNonvanishing_ZetaNonvanishingCriteria_le_div_add_one_or_add_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ZetaNonvanishing Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria
namespace Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria
theorem _root_.solution : FirstRelationTorsion := by
  intro A _ ℓ _ hℓ X u B r
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  have hm : 2 ≤ m := by omega
  have hcast : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
  have hfl : ⌊(B : ℝ) / (m : ℝ)⌋₊ = B / m := Nat.floor_div_eq_div B m
  rw [hcast, hfl]
  simp only [Nat.add_sub_cancel]
  set L := ⌈(r : ℝ) * ((m + 1 : ℕ) : ℝ) / (m : ℝ)⌉₊ with hLdef
  have hL : ∀ K, r * (m + 1) ≤ K * m → L ≤ K := fun K h => rel_ceil_le m r K (by omega) h
  have e : ((m + 1 : ℕ) : A) ^ (B / m + 1) * (u * X * (X + ((m + 1 : ℕ) : A)) ^ m) ^ r =
      u ^ r * (((m + 1 : ℕ) : A) ^ (B / m + 1) * X ^ r * (X + ((m + 1 : ℕ) : A)) ^ (m * r)) := by
    rw [pow_mul]; ring
  rw [e]
  apply Ideal.mul_mem_left
  have key := rel_key X ((m + 1 : ℕ) : A) 1 B L (m * r) r (B / m + 1) (by
    have := le_div_add_one_or_add_le m r B L (by omega) hL
    omega)
  rwa [pow_one] at key
end Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria
