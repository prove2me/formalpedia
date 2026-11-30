-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.network_to_eol
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:36:39.359584+00:00
-- url     : https://prove2.me/submissions/e29f2e44-5fa2-4b12-8c55-dcacf85c5856

import Theorems.hex_27.hex_48.Thm_NetworkEquilibriumCLS_LinearNash_NetEOL_approxquad_to_eol
import Theorems.hex_49.hex_74.Thm_NetworkEquilibriumCLS_LinearNash_NetEOL_network_to_approxquad
import Theorems.hex_72.hex_1f.Thm_ConstrSOSP_searchReduces_trans

open NetworkEquilibriumCLS.LinearNash

theorem solution : ∃ k : ℕ, SearchReduces (bounded networkSearch k) QuasiStrictNE.EndOfLine := by
  obtain ⟨k, hk⟩ := NetEOL.network_to_approxquad
  exact ⟨k, ConstrSOSP.searchReduces_trans _ _ _ hk NetEOL.approxquad_to_eol⟩
