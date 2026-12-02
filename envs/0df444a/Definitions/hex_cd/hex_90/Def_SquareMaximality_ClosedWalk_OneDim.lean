-- Prove2me | Definitions.hex_cd.hex_90.Def_SquareMaximality_ClosedWalk_OneDim
-- name    : SquareMaximality_ClosedWalk_OneDim
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T11:19:46.791139+00:00
-- url     : https://prove2.me/theorems/cd906773-fcf6-58e8-8c7f-aad8ce75f2ab
-- title:
--   One Dim
-- statement:
--   Definitions and structural lemmas for One Dim, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/OneDim.lean

import Definitions.hex_32.hex_63.Def_SquareMaximality_ClosedWalk_Counts
import Theorems.hex_68.hex_59.Thm_SquareMaximality_ClosedWalk_wordEquivSignSets_apply
attribute [local simp] SquareMaximality.ClosedWalk.wordEquivSignSets_apply


set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality
namespace ClosedWalk
abbrev OneWord (n : ℕ) := Fin n → Bool
def oneStepAt {n : ℕ} (γ : OneWord n) (j : ℕ) : ℤ :=
  if h : j < n then signValue (γ ⟨j, h⟩) else 0
def onePosition {n : ℕ} (γ : OneWord n) (t : ℕ) : ℤ :=
  ∑ j ∈ Finset.range t, oneStepAt γ j
@[simp] theorem onePosition_zero {n : ℕ} (γ : OneWord n) : onePosition γ 0 = 0 := by
  simp [onePosition]
def oneEndpoint {n : ℕ} (γ : OneWord n) : ℤ := onePosition γ n
theorem oneEndpoint_eq_sum {n : ℕ} (γ : OneWord n) :
    oneEndpoint γ = ∑ i, signValue (γ i) := by
  rw [oneEndpoint, onePosition]
  calc
    (∑ j ∈ Finset.range n, oneStepAt γ j) =
        ∑ i : Fin n,
          if h : i.1 < n then signValue (γ ⟨i.1, h⟩) else 0 :=
      (Fin.sum_univ_eq_sum_range
        (fun j => if h : j < n then signValue (γ ⟨j, h⟩) else 0) n).symm
    _ = ∑ i, signValue (γ i) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [i.2, dite_true]
def oneVisited {n : ℕ} (γ : OneWord n) : Finset ℤ :=
  (Finset.range (n + 1)).image (onePosition γ)
theorem oneVisited_nonempty {n : ℕ} (γ : OneWord n) : (oneVisited γ).Nonempty := by
  exact ⟨onePosition γ 0, Finset.mem_image.mpr ⟨0, by simp, rfl⟩⟩
@[simp] theorem zero_mem_oneVisited {n : ℕ} (γ : OneWord n) : 0 ∈ oneVisited γ := by
  rw [← onePosition_zero γ]
  exact Finset.mem_image.mpr ⟨0, by simp, rfl⟩
@[simp] theorem mem_oneVisited {n : ℕ} {γ : OneWord n} {k : ℤ} :
    k ∈ oneVisited γ ↔ ∃ t ≤ n, onePosition γ t = k := by
  simp only [oneVisited, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, by omega, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, by omega, rfl⟩
def IsBridge {n : ℕ} (γ : OneWord n) : Prop := oneEndpoint γ = 0
instance {n : ℕ} (γ : OneWord n) : Decidable (IsBridge γ) :=
  inferInstanceAs (Decidable (oneEndpoint γ = 0))
def bridges (n : ℕ) : Finset (OneWord n) := Finset.univ.filter IsBridge
@[simp] theorem mem_bridges {n : ℕ} {γ : OneWord n} : γ ∈ bridges n ↔ IsBridge γ := by
  simp [bridges]
def positiveSet {n : ℕ} (γ : OneWord n) : Finset (Fin n) :=
  Finset.univ.filter fun i => γ i = true
@[simp] theorem mem_positiveSet {n : ℕ} {γ : OneWord n} {i : Fin n} :
    i ∈ positiveSet γ ↔ γ i = true := by
  simp [positiveSet]
def oneWordEquivFinset (n : ℕ) : OneWord n ≃ Finset (Fin n) where
  toFun := positiveSet
  invFun s i := decide (i ∈ s)
  left_inv γ := by funext i; simp [positiveSet]
  right_inv s := by ext i; simp [positiveSet]
theorem oneEndpoint_eq_card {n : ℕ} (γ : OneWord n) :
    oneEndpoint γ = 2 * ((positiveSet γ).card : ℤ) - n := by
  rw [oneEndpoint_eq_sum]
  simpa only [positiveSet] using sum_signValue_eq_card γ
theorem isBridge_iff_card {a : ℕ} (γ : OneWord (2 * a)) :
    IsBridge γ ↔ (positiveSet γ).card = a := by
  rw [IsBridge, oneEndpoint_eq_card]
  constructor
  · intro h
    have hz : 2 * ((positiveSet γ).card : ℤ) = 2 * a := by
      push_cast at h ⊢
      omega
    exact_mod_cast (show (positiveSet γ).card = a by omega)
  · intro h
    rw [h]
    push_cast
    omega
def bridgeEvenEquiv (a : ℕ) :
    { γ : OneWord (2 * a) // IsBridge γ } ≃
      { s : Finset (Fin (2 * a)) // s.card = a } :=
  (oneWordEquivFinset (2 * a)).subtypeEquiv fun γ => isBridge_iff_card γ
def oneSpan {n : ℕ} (γ : OneWord n) : ℕ :=
  Int.toNat ((oneVisited γ).max' (oneVisited_nonempty γ) -
    (oneVisited γ).min' (oneVisited_nonempty γ))
end ClosedWalk
end SquareMaximality


