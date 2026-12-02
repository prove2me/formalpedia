-- Prove2me | Definitions.hex_2e.hex_82.Def_SquareMaximality_Dual_Encoding
-- name    : SquareMaximality_Dual_Encoding
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:22:12.581982+00:00
-- url     : https://prove2.me/theorems/2e82c790-321c-5b38-b1f4-c2f7fbee8316
-- title:
--   Encoding
-- statement:
--   Definitions and structural lemmas for Encoding, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Encoding.lean

import Definitions.hex_3a.hex_9a.Def_SquareMaximality_Dual_Vacancies
import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
import Theorems.hex_c1.hex_55.Thm_SquareMaximality_Boundary_mem_grid
attribute [local simp] SquareMaximality.Boundary.mem_grid


set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality
namespace Dual
def finGridEquiv (R S : ℕ) :
    (Fin (R + 1) × Fin (S + 1)) ≃ {z // z ∈ Boundary.grid R S} where
  toFun p := ⟨finPoint p, by
    rw [Boundary.mem_grid]
    exact ⟨Nat.le_of_lt_succ p.1.2, Nat.le_of_lt_succ p.2.2⟩⟩
  invFun z :=
    (⟨z.1.1, Nat.lt_succ_of_le (Boundary.mem_grid.mp z.2).1⟩,
      ⟨z.1.2, Nat.lt_succ_of_le (Boundary.mem_grid.mp z.2).2⟩)
  left_inv p := by
    apply Prod.ext <;> apply Fin.ext <;> rfl
  right_inv z := by
    apply Subtype.ext
    rfl
noncomputable def toPrimalVertices (R S : ℕ) (V : Finset Boundary.LatticePoint)
    (hV : V ⊆ Boundary.grid R S) : Finset (Fin (R + 1) × Fin (S + 1)) := by
  classical
  exact V.attach.image fun z =>
    (finGridEquiv R S).symm ⟨z.1, hV z.2⟩
theorem encodedVacancies_subset_grid (R S : ℕ) (A : Finset Point) :
    Boundary.encodedVacancies R S A ⊆ Boundary.grid R S := by
  intro z hz
  exact Finset.mem_filter.mp hz |>.1
noncomputable def encodedPrimalVacancies (R S : ℕ) (A : Finset Point) :
    Finset (Fin (R + 1) × Fin (S + 1)) :=
  toPrimalVertices R S (Boundary.encodedVacancies R S A)
    (encodedVacancies_subset_grid R S A)
end Dual
end SquareMaximality


