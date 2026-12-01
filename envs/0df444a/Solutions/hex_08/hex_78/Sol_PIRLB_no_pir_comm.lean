-- Prove2me | solution 1 for PIRLB.no_pir_comm
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-11-30T20:03:07.098413+00:00
-- url     : https://prove2.me/submissions/20e41ea8-aba7-480e-a3d6-9e9476c31b24
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_da.hex_61.Thm_PIRLB_no_pir
open Filter Topology

open PIRLB

theorem solution : ∃ N : ℕ, ∀ n ≥ N, ∀ (k s t q : ℕ) (ε δ : ℝ) (P : Scheme n k s),
    27 * s ≤ k → (k : ℝ) ≤ 0.19 * n → 1000 * Real.logb 2 n ≤ k → 2 * t ≤ n →
    (2 : ℝ) ^ (4 - (s : ℤ)) ≤ ε → δ ≤ ε / 3 →
    P.OracleFree → P.CommDetermined → P.TranscriptBits t → P.SrvQueries q →
    P.Correct ε → ¬ P.Private δ q := by
  obtain ⟨N, hN⟩ := no_pir
  refine ⟨N, ?_⟩
  intro n hn k s t q ε δ P hsk hkn hlog ht hε hδ hfree hcomm htr hq hcor
  apply hN n hn k s t q ε δ P hsk hkn hlog ht hε hδ hfree _ hq hcor
  obtain ⟨f, hf⟩ := hcomm
  intro ωO
  refine le_trans ?_ (htr ωO)
  have hsub : (Set.range fun a : DB n × Batch n k × P.ΩI × P.ΩS × P.ΩC =>
      P.view (P.run a.1 a.2.1 (ωO, a.2.2))) ⊆
      (fun tr : List Bits × List Bits => (tr.1, tr.2, f (P.oracle ωO) tr)) ''
      (Set.range fun a : DB n × Batch n k × P.ΩI × P.ΩS × P.ΩC =>
        let x := P.run a.1 a.2.1 (ωO, a.2.2)
        (x.cmsgs, x.smsgs)) := by
    rintro _ ⟨a, rfl⟩
    refine ⟨_, ⟨a, rfl⟩, ?_⟩
    have := hf a.1 a.2.1 (ωO, a.2.2)
    simp only [Scheme.view] at this ⊢
    rw [this]
  refine le_trans (Set.ncard_le_ncard hsub (Set.Finite.image _ (Set.finite_range _))) ?_
  exact Set.ncard_image_le (Set.finite_range _)
