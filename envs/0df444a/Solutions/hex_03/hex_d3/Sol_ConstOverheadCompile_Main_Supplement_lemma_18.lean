-- Prove2me | solution 1 for ConstOverheadCompile.Main.Supplement.lemma_18
-- status  : ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-12-07T20:15:58.747963+00:00
-- url     : https://prove2.me/submissions/9f515702-2b56-4adf-a77e-a7fd8c60eb7d

import Mathlib
import Definitions.hex_a2.hex_9e.Def_ConstOverheadCompile_Main_GateSets
import Definitions.hex_d0.hex_b4.Def_ConstOverheadCompile_Main_Supplement_AppendixModels
import Theorems.hex_f8.hex_8e.Thm_ConstOverheadCompile_Main_Supplement_clean_boolean_compile
import Theorems.hex_fd.hex_99.Thm_ConstOverheadCompile_Main_Supplement_gap_tree_boolean_linear
open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement
open AppendixModels
theorem solution :
    ∀ κ : ℕ, 1 ≤ κ → ∃ C : ℕ, ∀ n M : ℕ, 1 ≤ n → 1 ≤ M → n ≤ κ * M → M ≤ κ * n →
      let d := Nat.clog 2 (M + 1)
      ∃ (b : ℕ) (U : Circuit CliffordT (((d + M) + treeWidth M) + b)),
        U.size ≤ C * n ∧ treeWidth M + b ≤ C * n ∧
        ∀ (k : ℕ), k ≤ M → ∀ s : Qubits M,
          let ks := Fin.append (natToBits d k) s
          act U.unitary (inputState (Fin.append ks (fun _ : Fin (treeWidth M) => false)) b) =
            inputState (Fin.append ks (gapTree s k n)) b := by
  intro κ hκ
  obtain ⟨C,hC⟩ := gap_tree_boolean_linear κ hκ
  refine ⟨198*C,?_⟩
  intro n M hn hM hnm hmn
  obtain ⟨c,hsize,heval⟩ := hC n M hn hM hnm hmn
  obtain ⟨U,hU,hact⟩ := clean_boolean_compile c
  refine ⟨c.size,U,?_,?_,?_⟩
  · calc
      U.size ≤ 33*(6*c.size+treeWidth M) := hU
      _ ≤ 198*(c.size+treeWidth M) := by omega
      _ ≤ (198*C)*n := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hsize
  · rw [Nat.mul_assoc]
    calc
      treeWidth M+c.size ≤ C*n := by omega
      _ ≤ 198*(C*n) := by omega
  · intro k hk s
    dsimp
    rw [hact,heval k hk s]
