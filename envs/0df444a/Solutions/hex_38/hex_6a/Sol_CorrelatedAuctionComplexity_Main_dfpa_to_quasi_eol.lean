-- Prove2me | solution 1 for CorrelatedAuctionComplexity.Main.dfpa_to_quasi_eol
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:35:28.215107+00:00
-- url     : https://prove2.me/submissions/9acca1c1-3434-47cd-9b83-9d48922b2e6f

import Theorems.hex_28.hex_98.Thm_CorrelatedAuctionComplexity_Main_grid_fixpoint_eol
import Theorems.hex_ad.hex_2f.Thm_CorrelatedAuctionComplexity_Main_MemL_mem_poly
import Theorems.hex_26.hex_9b.Thm_CorrelatedAuctionComplexity_Main_MemL_spec_cube
import Theorems.hex_e9.hex_c9.Thm_CorrelatedAuctionComplexity_Main_MemL_spec_answer

set_option autoImplicit false

open CorrelatedAuctionComplexity.Main CorrelatedAuctionComplexity.Main.MemL

theorem solution (ε : ℚ) (hε : 0 < ε) :
    CardinalMatching.SearchReduces (dAuctionSearch ε) QuasiStrictNE.EndOfLine := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_poly ε
  refine grid_fixpoint_eol (dAuctionSearch ε) dimOf (MOf ε) (LOf ε) (cubeMap ε) (ansOf ε)
    h1 h2 h3 h4 (fun s hs => ?_)
  obtain ⟨a, b, c, d⟩ := spec_cube ε hε s hs
  exact ⟨a, b, c, d, fun z hz hg hc => spec_answer ε hε s hs z hz hg hc⟩
