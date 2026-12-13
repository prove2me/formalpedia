-- Prove2me | Definitions.hex_99.hex_47.Def_VSubmissionOAICombinatoricsProgressionColoringUniformTransfer
-- name    : VSubmissionOAICombinatoricsProgressionColoringUniformTransfer
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T08:14:51.16184+00:00
-- url     : https://prove2.me/theorems/9947cc41-ac7d-56ab-9743-f6fd0013726b
-- title:
--   Van der Waerden module Submission.OAI.Combinatorics.ProgressionColoring.UniformTransfer
-- statement:
--   Module `Submission.OAI.Combinatorics.ProgressionColoring.UniformTransfer` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Definitions.hex_11.hex_6b.Def_VSubmissionOAICombinatoricsProgressionColoringDigitProductBounds
import Definitions.hex_c8.hex_4b.Def_VSubmissionOAICombinatoricsProgressionColoringGrowthConsequences

namespace OAI

namespace QuantitativeVanDerWaerden

open Filter

/-- One threshold supplies actual avoiding cyclic colorings independently
of the eventual number of colors. This is a proposition, not an axiom. -/
def CyclicLowerBound (c : ℝ) : Prop :=
  ∃ K : ℕ, ∀ k ≥ K, ∃ N : ℕ,
    2 ≤ N ∧ (k : ℝ) ^ (c * k) ≤ (N : ℝ) ∧
      ∃ C : ZMod N → Bool, CyclicAvoids C k

/-- The same cyclic coloring works for every number of digits. -/
theorem uniform_lower_of_cyclicLowerBound {c : ℝ} (hcyclic : CyclicLowerBound c) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ r ≥ 2,
      (k : ℝ) ^ (c * k * (Nat.log 2 r : ℝ)) < (W r k : ℝ) := by
  obtain ⟨K, hK⟩ := hcyclic
  refine ⟨max K 2, ?_⟩
  intro k hk r hr
  have hk2 : 2 ≤ k := (le_max_right K 2).trans hk
  obtain ⟨N, hN, hsize, C, hC⟩ := hK k ((le_max_left K 2).trans hk)
  have hprod := cyclic_binary_color_lower hN hk2 hr hC
  calc
    (k : ℝ) ^ (c * k * (Nat.log 2 r : ℝ)) =
        ((k : ℝ) ^ (c * k)) ^ Nat.log 2 r :=
      Real.rpow_mul_natCast (Nat.cast_nonneg k) _ _
    _ ≤ (N : ℝ) ^ Nat.log 2 r :=
      pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg k) _) hsize _
    _ < (W r k : ℝ) := by exact_mod_cast hprod

/-- The fixed-color full limit from a proved cyclic construction. -/
theorem kthRoot_tendsto_of_cyclicLowerBound {c : ℝ} (hc : 0 < c)
    (hcyclic : CyclicLowerBound c) {r : ℕ} (hr : 2 ≤ r) :
    Tendsto (fun k : ℕ => (W r k : ℝ) ^ (1 / (k : ℝ))) atTop atTop := by
  obtain ⟨K, hK⟩ := uniform_lower_of_cyclicLowerBound hcyclic
  exact fixed_color_kthRoot_tendsto (F := fun r k => (W r k : ℝ))
    (c := c) (K := K) (r := r) hc hK hr

/-- The infimum over all color counts retains one absolute threshold. -/
theorem length_rate_tendsto_of_cyclicLowerBound {c : ℝ} (hc : 0 < c)
    (hcyclic : CyclicLowerBound c) :
    Tendsto (fun k : ℕ => ⨅ r : {r : ℕ // 2 ≤ r},
      Real.log (W r.val k : ℝ) / ((k : ℝ) * Real.log (r.val : ℝ))) atTop atTop := by
  obtain ⟨K, hK⟩ := uniform_lower_of_cyclicLowerBound hcyclic
  exact uniform_length_rate_tendsto (F := fun r k => (W r k : ℝ))
    (c := c) (K := K) hc hK

end QuantitativeVanDerWaerden

end OAI


