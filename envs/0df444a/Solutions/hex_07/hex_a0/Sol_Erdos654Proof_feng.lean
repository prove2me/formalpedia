-- Prove2me | solution 1 for Erdos654Proof.feng
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T13:42:55.429454+00:00
-- url     : https://prove2.me/submissions/79c43313-0a18-4fa2-b718-4e9bcc82f77d

module
public import Mathlib
public import Definitions.hex_88.hex_2d.Def_Erdos654Palomar_Solution
public import Theorems.hex_5b.hex_be.Thm_Erdos654Proof_card_A
public import Theorems.hex_28.hex_09.Thm_Erdos654Proof_noFourConcyclic_A
public import Theorems.hex_0e.hex_41.Thm_Erdos654Proof_distinctDistancesFrom_A_lt

set_option autoImplicit true
@[expose] public section
public section
open scoped EuclideanGeometry Finset
open Filter Finset EuclideanGeometry
open Erdos654Proof
namespace Erdos654Proof
theorem _root_.solution (m : ℕ) (hm : 1 ≤ m) :
    ∃ A : Finset ℝ², #A = 4 * m ∧ NoFourConcyclic A ∧
      ∀ x ∈ A, distinctDistancesFrom A x < 3 * m :=
  ⟨A m, card_A m, noFourConcyclic_A m, distinctDistancesFrom_A_lt m hm⟩
end Erdos654Proof
