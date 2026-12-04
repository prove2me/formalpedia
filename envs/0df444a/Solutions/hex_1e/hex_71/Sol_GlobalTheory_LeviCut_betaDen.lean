-- Prove2me | solution 1 for GlobalTheory.LeviCut.betaDen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:20:55.67375+00:00
-- url     : https://prove2.me/submissions/9817fc66-46bd-407e-9ec1-98c5936cac08

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_07.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BetaIntegralDenominatorBound
import Theorems.hex_d1.hex_81.Thm_GlobalTheory_BetaDenProof_dvd_lam_of_le
import Theorems.hex_b6.hex_55.Thm_GlobalTheory_BetaDenProof_beta_dvd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LeviCut
namespace GlobalTheory.LeviCut
theorem _root_.solution : GlobalTheory.LeviCut.BetaDen := by
  intro l w hl
  refine ⟨∏ s ∈ Finset.Icc 1 w, ordCompl[l] s, ?_, ?_⟩
  · intro hd
    obtain ⟨s, hs, hds⟩ := (Prime.dvd_finset_prod_iff hl.prime _).mp hd
    have : s ≠ 0 := by have := (Finset.mem_Icc.mp hs).1; omega
    exact Nat.not_dvd_ordCompl hl this hds
  · intro j k hjk
    exact GlobalTheory.BetaDenProof.beta_dvd (fun t ht htw => GlobalTheory.BetaDenProof.dvd_lam_of_le hl ht htw) k j hjk
end GlobalTheory.LeviCut
