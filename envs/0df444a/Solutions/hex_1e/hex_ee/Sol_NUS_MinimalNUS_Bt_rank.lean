-- Prove2me | solution 1 for NUS.MinimalNUS.Bt_rank
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:59:50.393983+00:00
-- url     : https://prove2.me/submissions/3ca42573-da77-4567-b25e-26ebe940cd7f

import Definitions.hex_f7.hex_92.Def_NUSLean_Defs
import Definitions.hex_87.hex_7e.Def_NUSLean_Derangement
import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice

set_option autoImplicit false
open NUS
open Finset Matrix
variable {n : ℕ}
open NUS.MinimalNUS
variable {p : ℕ} (S : MinimalNUS p n)
variable [Fact p.Prime]
namespace NUS.MinimalNUS
theorem _root_.solution : (Bt S).rank = 2 := by
  have hn := S.two_le
  have i₀ : Fin n := ⟨0, by omega⟩
  have i₁ : Fin n := ⟨1, by omega⟩
  have hli : LinearIndependent (ZMod p) (Bt S).row := by
    have hrow : (Bt S).row = ![fun _ => (1 : ZMod p), fun i => S.a i] := rfl
    rw [hrow, linearIndependent_fin2]
    constructor
    · -- the label vector is nonzero: `a` is injective and `n ≥ 2`
      intro hzero
      have h0 : S.a ⟨0, by omega⟩ = 0 := congrFun (by simpa using hzero) _
      have h1 : S.a ⟨1, by omega⟩ = 0 := congrFun (by simpa using hzero) _
      have := S.a.injective (h0.trans h1.symm)
      simp [Fin.ext_iff] at this
    · -- no multiple of the label vector is the all-ones vector
      intro c hc
      have h0 : c * S.a ⟨0, by omega⟩ = 1 := congrFun (by simpa using hc) _
      have h1 : c * S.a ⟨1, by omega⟩ = 1 := congrFun (by simpa using hc) _
      have hc0 : c ≠ 0 := by
        intro h
        rw [h, zero_mul] at h0
        exact zero_ne_one h0
      have : S.a ⟨0, by omega⟩ = S.a ⟨1, by omega⟩ :=
        mul_left_cancel₀ hc0 (h0.trans h1.symm)
      have := S.a.injective this
      simp [Fin.ext_iff] at this
  have := hli.rank_matrix
  simpa using this
end NUS.MinimalNUS
