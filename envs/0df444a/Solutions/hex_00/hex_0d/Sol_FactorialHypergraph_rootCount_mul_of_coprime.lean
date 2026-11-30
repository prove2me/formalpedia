-- Prove2me | solution 1 for FactorialHypergraph.rootCount_mul_of_coprime
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:29:21.444428+00:00
-- url     : https://prove2.me/submissions/40992a5a-3cd5-49df-bcf1-9a0a74fed63e

import Definitions.hex_47.hex_5c.Def_FactorialHypergraph_A3Mertens
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Theorems.hex_58.hex_fe.Thm_FactorialHypergraph_dvd_fq_congr

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (h : Nat.Coprime m n) :
    rootCount (m * n) = rootCount m * rootCount n := by
  classical
  unfold rootCount
  rw [← Finset.card_product]
  refine Finset.card_bij (fun x _ => (x % m, x % n)) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range]
    refine ⟨⟨Nat.mod_lt _ (Nat.pos_of_ne_zero hm), ?_⟩, ⟨Nat.mod_lt _ (Nat.pos_of_ne_zero hn), ?_⟩⟩
    · exact (dvd_fq_congr (Nat.mod_modEq x m)).mpr (dvd_trans ⟨n, rfl⟩ hx.2)
    · exact (dvd_fq_congr (Nat.mod_modEq x n)).mpr (dvd_trans ⟨m, by ring⟩ hx.2)
  · intro x hx y hy hxy
    simp only [Finset.mem_filter, Finset.mem_range] at hx hy
    simp only [Prod.mk.injEq] at hxy
    exact Nat.ModEq.eq_of_lt_of_lt
      ((Nat.modEq_and_modEq_iff_modEq_mul h).mp ⟨hxy.1, hxy.2⟩) hx.1 hy.1
  · intro b hb
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hb
    obtain ⟨⟨hb1, hb2⟩, ⟨hb3, hb4⟩⟩ := hb
    obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder h b.1 b.2
    have hkm : k % (m * n) ≡ k [MOD m] := (Nat.mod_modEq k (m * n)).of_dvd ⟨n, rfl⟩
    have hkn : k % (m * n) ≡ k [MOD n] := (Nat.mod_modEq k (m * n)).of_dvd ⟨m, by ring⟩
    have e1 : k % (m * n) % m = b.1 := by
      have h' : k % (m * n) ≡ b.1 [MOD m] := hkm.trans hk1
      unfold Nat.ModEq at h'
      rwa [Nat.mod_eq_of_lt hb1] at h'
    have e2 : k % (m * n) % n = b.2 := by
      have h' : k % (m * n) ≡ b.2 [MOD n] := hkn.trans hk2
      unfold Nat.ModEq at h'
      rwa [Nat.mod_eq_of_lt hb3] at h'
    refine ⟨k % (m * n), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt _ (by positivity), h.mul_dvd_of_dvd_of_dvd ?_ ?_⟩
      · exact (dvd_fq_congr (hkm.trans hk1)).mpr hb2
      · exact (dvd_fq_congr (hkn.trans hk2)).mpr hb4
    · simp [e1, e2]
end FactorialHypergraph
