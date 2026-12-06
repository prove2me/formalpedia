-- Prove2me | solution 1 for ssc_d1_taper_degree
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:35.474044+00:00
-- url     : https://prove2.me/submissions/07e04e1f-5eb9-447f-a9c8-d494dd98a53f

import Definitions.hex_44.hex_b0.Def_SscDyadic
import Theorems.hex_9d.hex_34.Thm_ssc_d1_grid_shells
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith


theorem solution (a u M : ℕ) (hu : 0 < u) (uM : u ≤ M) :
    let h := (3*M+u-1)/u
    let order := fun t : Ssc.D1.Grid a => h*(u-Ssc.D1.gridLevel t)
    let nodes := (Finset.univ.erase 0).filter (fun t => 0 < order t)
    M*(2*2^a-1) < nodes.sum order ∧ ∀ t, order t ≤ 4*M := by
  let h := (3*M+u-1)/u
  let order := fun t : Ssc.D1.Grid a => h*(u-Ssc.D1.gridLevel t)
  let nodes := (Finset.univ.erase (0:Ssc.D1.Grid a)).filter (fun t => 0 < order t)
  have prodHi : h*u ≤ 3*M+u-1 := Nat.div_mul_le_self _ _
  have prodLo : 3*M ≤ h*u := by
    have split := Nat.div_add_mod (3*M+u-1) u
    have rem := Nat.mod_lt (3*M+u-1) hu
    change 3*M ≤ ((3*M+u-1)/u)*u
    rw [Nat.mul_comm ((3*M+u-1)/u) u]
    omega
  have sub : Ssc.D1.gridShell a 0 ⊆ nodes := by
    intro t ht
    obtain ⟨nz,zero⟩ := Finset.mem_filter.mp ht
    apply Finset.mem_filter.mpr
    refine ⟨nz,?_⟩
    change 0 < h*(u-Ssc.D1.gridLevel t)
    rw [zero,Nat.sub_zero]
    omega
  have lower : (2^a)*(h*u) ≤ nodes.sum order := by
    calc
      _ = (Ssc.D1.gridShell a 0).sum (fun _ => h*u) := by
        simp [ssc_d1_grid_shells a 0 (Nat.zero_le a)]
      _ = (Ssc.D1.gridShell a 0).sum order := by
        apply Finset.sum_congr rfl
        intro t ht
        simp [order,(Finset.mem_filter.mp ht).2]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  refine ⟨?_,fun t => (Nat.mul_le_mul_left h (Nat.sub_le _ _)).trans (by omega)⟩
  have p := Nat.mul_le_mul_left (2^a) prodLo
  have two : 0 < 2^a := Nat.two_pow_pos _
  have growth : 2*2^a-1 < 3*2^a := by omega
  calc
    _ < M*(3*2^a) := Nat.mul_lt_mul_of_pos_left growth (hu.trans_le uM)
    _ = 2^a*(3*M) := by ring
    _ ≤ _ := p.trans lower
