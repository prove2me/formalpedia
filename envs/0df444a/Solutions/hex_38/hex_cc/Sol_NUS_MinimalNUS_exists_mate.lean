-- Prove2me | solution 1 for NUS.MinimalNUS.exists_mate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:20:25.32129+00:00
-- url     : https://prove2.me/submissions/98e688e9-901a-493d-a2e6-5e656ada46c1

import Definitions.hex_f7.hex_92.Def_NUSLean_Defs
import Definitions.hex_87.hex_7e.Def_NUSLean_Derangement
import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Theorems.hex_9c.hex_64.Thm_NUS_MinimalNUS_isPairFrom_pairMul
import Theorems.hex_d4.hex_7c.Thm_NUS_MinimalNUS_sum_pairMul

set_option autoImplicit false
open NUS
open Finset Matrix
variable {n : ℕ}
open NUS.MinimalNUS
variable {p : ℕ} (S : MinimalNUS p n)
namespace NUS.MinimalNUS
theorem _root_.solution (t : Sym2 (Fin n)) :
    ∃ t' : Sym2 (Fin n), t' ≠ t ∧ S.sumMap t' = S.sumMap t := by
  obtain ⟨m', ⟨hcard, hmem⟩, hne, hsum⟩ := S.nus (S.pairMul t) (S.isPairFrom_pairMul t)
  obtain ⟨c, d, rfl⟩ := Multiset.card_eq_two.mp hcard
  obtain ⟨i', -, hi'⟩ := Finset.mem_map.mp (hmem c (by simp))
  obtain ⟨j', -, hj'⟩ := Finset.mem_map.mp (hmem d (by simp))
  refine ⟨s(i', j'), fun hEq => hne ?_, ?_⟩
  · have : S.pairMul s(i', j') = S.pairMul t := by rw [hEq]
    rw [pairMul_mk, hi', hj'] at this
    exact this
  · have : ({c, d} : Multiset (ZMod p)).sum = S.sumMap t := by rw [hsum, S.sum_pairMul]
    rw [sumMap_mk, hi', hj']
    simpa using this
end NUS.MinimalNUS
