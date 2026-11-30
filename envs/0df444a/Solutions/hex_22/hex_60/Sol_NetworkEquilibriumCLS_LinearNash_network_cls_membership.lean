-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.network_cls_membership
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:46:36.477309+00:00
-- url     : https://prove2.me/submissions/7aecc85d-7769-4379-8ace-b1a1726da469

import Theorems.hex_ec.hex_a3.Thm_NetworkEquilibriumCLS_LinearNash_network_tfnp
import Theorems.hex_3c.hex_8a.Thm_NetworkEquilibriumCLS_LinearNash_network_to_eol
import Theorems.hex_c6.hex_27.Thm_NetworkEquilibriumCLS_LinearNash_network_to_localopt
import Theorems.hex_88.hex_ab.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_kkt2d_to_cls
import Theorems.hex_cf.hex_61.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_either_of_reduces
import Theorems.hex_99.hex_90.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_either_to_kkt2d
import Theorems.hex_b3.hex_dc.Thm_ConstrSOSP_iter_pls_complete
import Theorems.hex_72.hex_1f.Thm_ConstrSOSP_searchReduces_trans

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.FGHS22

theorem NCMAux.bounded_mono (S T : SearchProblem) (k k' : ℕ) (hk : k ≤ k')
    (h : SearchReduces (bounded S k) T) : SearchReduces (bounded S k') T := by
  obtain ⟨f, g, hf, hg, hfg⟩ := h
  refine ⟨f, g, hf, hg, fun s hs => ?_⟩
  obtain ⟨h1, h2⟩ := hfg s hs
  refine ⟨h1, fun t ht => ?_⟩
  obtain ⟨ha, hl⟩ := h2 t ht
  refine ⟨ha, le_trans hl ?_⟩
  exact Nat.add_le_add (Nat.pow_le_pow_right (Nat.succ_pos _) hk) hk

theorem solution : ∃ k : ℕ, InCLS (bounded networkSearch k) := by
  obtain ⟨k₀, hT⟩ := network_tfnp
  obtain ⟨k₁, hE⟩ := network_to_eol
  obtain ⟨k₂, hL⟩ := network_to_localopt
  refine ⟨max k₀ (max k₁ k₂), hT _ (le_max_left _ _), ?_⟩
  have hE' := NCMAux.bounded_mono _ _ _ (max k₀ (max k₁ k₂)) (le_trans (le_max_left _ _) (le_max_right _ _)) hE
  have hL' := NCMAux.bounded_mono _ _ _ (max k₀ (max k₁ k₂)) (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hEi := either_of_reduces _ _ _ hE' (ConstrSOSP.searchReduces_trans _ _ _ hL' ConstrSOSP.iter_pls_complete.1)
  exact ConstrSOSP.searchReduces_trans _ _ _ hEi (ConstrSOSP.searchReduces_trans _ _ _ either_to_kkt2d kkt2d_to_cls)
