-- Prove2me | solution 1 for RhoMin.isChain_of_fits
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-11-28T12:41:14.725753+00:00
-- url     : https://prove2.me/submissions/7e27fba7-5623-4cda-84bf-7c33757e9054

import Definitions.hex_a7.hex_e6.Def_RhoMin_Defs
import Definitions.hex_c0.hex_57.Def_RhoMin_Dir
import Definitions.hex_94.hex_b5.Def_RhoMin_Piece
import Definitions.hex_e2.hex_48.Def_RhoMin_Orient
import Definitions.hex_32.hex_1e.Def_RhoMin_Gadget
import Definitions.hex_e4.hex_fe.Def_RhoMin_Every
import Definitions.hex_a5.hex_cc.Def_RhoMin_Split
import Theorems.hex_a3.hex_1f.Thm_RhoMin_arc_cases
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace RhoMin

namespace Pieces

theorem offs_zero (P : Pieces) : P.offs 0 = P.p := by simp [offs]

theorem offs_succ (P : Pieces) (j : ℕ) : P.offs (j + 1) = P.offs j + P.r j + 3 := by
  simp only [offs, Finset.sum_range_succ]; omega

theorem offs_le (P : Pieces) {i j : ℕ} (h : i ≤ j) : P.offs i ≤ P.offs j := by
  induction j with
  | zero => rw [Nat.le_zero.1 h]
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h' | h'
    · have := ih (by omega); rw [offs_succ]; omega
    · rw [show i = j + 1 by omega]

theorem offs_lt (P : Pieces) {i j : ℕ} (h : i < j) : P.offs (i + 1) ≤ P.offs j := P.offs_le h

theorem mem_M (P : Pieces) (j x : ℕ) :
    x ∈ P.toData.M j ↔ P.offs j < x ∧ x < P.offs (j + 1) := by
  simp only [ChainData.M, toData, Finset.mem_insert, Finset.mem_Ico, offs_succ]
  omega

theorem mem_I (P : Pieces) (j x : ℕ) :
    x ∈ P.toData.I j ↔ P.offs j + 2 ≤ x ∧ x < P.offs j + 2 + P.r j := by
  simp [toData]

theorem mem_X (P : Pieces) (x : ℕ) :
    x ∈ P.toData.X ↔ P.p ≤ x ∧ x < P.offs P.K + if P.eps then 1 else 0 := by
  simp [toData]

/-- Every position of the chain lies in a block, or is the appended point. -/
theorem locate (P : Pieces) {u : ℕ} (hu : P.p ≤ u) :
    ∀ K, u < P.offs K → ∃ j < K, P.offs j ≤ u ∧ u < P.offs (j + 1)
  | 0, h => by rw [offs_zero] at h; omega
  | K + 1, h => by
    by_cases h' : u < P.offs K
    · obtain ⟨j, hj, h1⟩ := locate P hu K h'
      exact ⟨j, by omega, h1⟩
    · exact ⟨K, by omega, by omega, h⟩

end Pieces

section fits
variable {f : ℕ → ℕ} {P : Pieces}

theorem offs_strict (P : Pieces) {i j : ℕ} (h : i < j) : P.offs i < P.offs j := by
  have := P.offs_lt h; have := P.offs_succ i; omega

end fits
end RhoMin

open RhoMin
variable {f : ℕ → ℕ} {P : Pieces}

theorem solution (hF : Fits f P) : IsChain (Arc f) P.toData where
  cover := by
    intro x hx
    rw [Pieces.mem_X] at hx
    show x = P.offs 0 ∨ ∃ j < P.K, x ∈ P.toData.M j ∨ x = P.offs (j + 1)
    by_cases hxK : x < P.offs P.K
    · obtain ⟨j, hj, h1, h2⟩ := P.locate hx.1 P.K hxK
      by_cases hxj : x = P.offs j
      · rcases j with _ | j
        · left; exact hxj
        · right; exact ⟨j, by omega, Or.inr hxj⟩
      · right; exact ⟨j, hj, Or.inl ((P.mem_M j x).2 ⟨by omega, h2⟩)⟩
    · have hx2 := hx.2
      have : x = P.offs P.K := by split_ifs at hx2 <;> omega
      rcases hK : P.K with _ | K
      · left; rw [this, hK]
      · right; exact ⟨K, by omega, Or.inr (by rw [this, hK])⟩
  Mdisj := by
    intro i hi j hj hij x hxi hxj
    rw [P.mem_M] at hxi hxj
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · have := P.offs_lt h; omega
    · have := P.offs_lt h; omega
  zM := by
    intro i hi j hj hx
    change P.offs i ∈ P.toData.M j at hx
    rw [P.mem_M] at hx
    rcases Nat.lt_or_ge j i with h | h
    · have := P.offs_le (show j + 1 ≤ i from h); omega
    · have := P.offs_le h; omega
  zne := by
    intro i hi j hj h
    change P.offs i = P.offs j at h
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h' | h'
    · have := offs_strict P h'; omega
    · have := offs_strict P h'; omega
  aI := by intro j hj; simp [Pieces.toData]
  bI := by intro j hj; simp [Pieces.toData] <;> omega
  ab := by intro j hj; simp [Pieces.toData] <;> omega
  inM := by
    intro j hj u v hu hv huM hvM huv
    rw [P.mem_M] at huM hvM
    obtain ⟨j', hj', hc⟩ := arc_cases hF hu hv huv
    show (u = P.offs j ∧ v = P.offs j + 1) ∨ (u = P.offs (j + 1) ∧ v = P.offs j + P.r j + 2)
    have hs := P.offs_succ j
    have hs' := P.offs_succ j'
    rcases lt_trichotomy j j' with h | rfl | h
    · have := P.offs_lt h
      rcases hc with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hc with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · have := P.offs_lt h
      rcases hc with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
  outM := by
    intro j hj u v hu hv huM hvM huv
    rw [P.mem_M] at huM hvM
    obtain ⟨j', hj', hc⟩ := arc_cases hF hu hv huv
    show (u = P.offs j + 1 ∧ v = P.offs (j + 1)) ∨ (u = P.offs j + P.r j + 2 ∧ v = P.offs j)
    have hs := P.offs_succ j
    have hs' := P.offs_succ j'
    rcases lt_trichotomy j j' with h | rfl | h
    · have := P.offs_lt h
      rcases hc with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hc with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · have := P.offs_lt h
      rcases hc with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
  inI := by
    intro j hj u v hu hv huI hvI huv
    rw [P.mem_I] at huI hvI
    obtain ⟨j', hj', hc⟩ := arc_cases hF hu hv huv
    show (u = P.offs j + 1 ∧ v = P.offs j + P.r j + 1) ∨ (u = P.offs j + P.r j + 2 ∧ v = P.offs j + 2)
    have hs := P.offs_succ j
    have hs' := P.offs_succ j'
    rcases lt_trichotomy j j' with h | rfl | h
    · have := P.offs_lt h
      rcases hc with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hc with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · have := P.offs_lt h
      rcases hc with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
  outI := by
    intro j hj u v hu hv huI hvI huv
    rw [P.mem_I] at huI hvI
    obtain ⟨j', hj', hc⟩ := arc_cases hF hu hv huv
    show (u = P.offs j + 2 ∧ v = P.offs j + 1) ∨ (u = P.offs j + P.r j + 1 ∧ v = P.offs j + P.r j + 2)
    have hs := P.offs_succ j
    have hs' := P.offs_succ j'
    rcases lt_trichotomy j j' with h | rfl | h
    · have := P.offs_lt h
      rcases hc with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hc with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · have := P.offs_lt h
      rcases hc with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
