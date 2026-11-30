-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KMajSum.summable_lattice_majorant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:10:42.595269+00:00
-- url     : https://prove2.me/submissions/3ed00796-171c-4f74-a839-34a5db0079b7

import Mathlib
import Definitions.hex_09.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableLatticeHeightSeries
import Theorems.hex_6b.hex_38.Thm_GlobalTheory_CompanionTheory_KMajSum_place_nonneg
import Theorems.hex_bb.hex_55.Thm_GlobalTheory_CompanionTheory_KMajSum_bump_nonneg
import Theorems.hex_18.hex_81.Thm_GlobalTheory_CompanionTheory_KMajSum_summable_bump
import Theorems.hex_8c.hex_01.Thm_GlobalTheory_CompanionTheory_KMajSum_term_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Filter Topology
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KMajSum
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.CompanionTheory.KMajSum
theorem _root_.solution :
    ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 → IsTotallyComplex K →
      ∀ (w : InfinitePlace K) (M : ℕ), 0 < M →
        Summable (fun p : K × K × K =>
          if (∃ a : 𝓞 K, (a : K) = (M : K) * p.1) ∧ (∃ a : 𝓞 K, (a : K) = (M : K) * p.2.1) ∧
              (∃ a : 𝓞 K, (a : K) = (M : K) * p.2.2) then
            ((1 + w p.1 + w p.2.1) ^ 5 * (1 + w p.2.2) ^ 3)⁻¹ else (0 : ℝ)) := by
  intro K _ _ h2 hc w M hM
  have hb := summable_bump h2 hc w hM
  have hn : 0 ≤ bump w M := fun x => bump_nonneg w M x
  have hBC := hb.mul_of_nonneg hb hn hn
  have hnBC : 0 ≤ fun t : K × K => bump w M t.1 * bump w M t.2 := fun t =>
    mul_nonneg (bump_nonneg w M _) (bump_nonneg w M _)
  have hABC := hb.mul_of_nonneg hBC hn hnBC
  refine Summable.of_nonneg_of_le ?_ ?_ hABC
  · rintro ⟨x, y, z⟩
    have h1 := place_nonneg w x
    have h3 := place_nonneg w y
    have h4 := place_nonneg w z
    dsimp only
    split_ifs <;> positivity
  · rintro ⟨x, y, z⟩
    dsimp only
    split_ifs with h
    · obtain ⟨h1, h3, h4⟩ := h
      simp only [bump]
      rw [if_pos h1, if_pos h3, if_pos h4]
      exact term_le (place_nonneg w x) (place_nonneg w y) (place_nonneg w z)
    · exact mul_nonneg (bump_nonneg w M _) (mul_nonneg (bump_nonneg w M _) (bump_nonneg w M _))
end GlobalTheory.CompanionTheory.KMajSum
