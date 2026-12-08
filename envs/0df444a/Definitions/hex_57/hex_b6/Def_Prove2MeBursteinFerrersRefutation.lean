-- Prove2me | Definitions.hex_57.hex_b6.Def_Prove2MeBursteinFerrersRefutation
-- name    : Prove2MeBursteinFerrersRefutation
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:07:02.171651+00:00
-- url     : https://prove2.me/theorems/57b68186-346b-5e08-bf1f-b7715e15b0d7
-- title:
--   Burstein’s two refined Ferrers avoidance classes differ for every suffix — definitions
-- statement:
--   The first k+3 rows have full width and the remaining widths fall by one each time. The empty-descent-top fiber consists of traversals increasing along the first block. Pattern containment requires every selected value to fit into every selected row, as well as matching the relative order.
-- source:
--   Alexander Burstein, Distribution of sets of descent tops and descent bottoms on restricted permutations, Conjectures 16 and 17, https://arxiv.org/html/2306.08065v6#S4

import Mathlib

namespace Prove2MeBursteinFerrersRefutation

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

def Contains {m n : ℕ} (pattern : Fin m → ℕ) (p : Perm n) : Prop :=
  ∃ σ : Fin m → Fin n, StrictMono σ ∧
    ∀ i j, (p (σ i)).val < (p (σ j)).val ↔ pattern i < pattern j

def width (k : ℕ) (row : Fin (2*k+4)) : ℕ :=
  if row.val < k+3 then 2*k+4 else 2*k+4-(row.val-(k+3)+1)

def Traversal (k : ℕ) (p : Perm (2*k+4)) : Prop :=
  ∀ i, (p i).val+1 ≤ width k i

def EmptyDescentTops (k : ℕ) (p : Perm (2*k+4)) : Prop :=
  ∀ i j : Fin (2*k+4), i < j → j.val < k+3 → p i < p j

def combinedPattern {k : ℕ} (headPattern : Fin 3 → ℕ) (σ : Perm k) (i : Fin (3+k)) : ℕ :=
  if h : i.val<3 then headPattern ⟨i.val,h⟩ else
    4 + (σ ⟨i.val-3, by have hi := i.isLt; omega⟩).val

def BoardContains {k : ℕ} (pattern : Fin (3+k) → ℕ) (p : Perm (2*k+4)) : Prop :=
  ∃ ρ : Fin (3+k) → Fin (2*k+4), StrictMono ρ ∧
    (∀ i j, (p (ρ i)).val < (p (ρ j)).val ↔ pattern i < pattern j) ∧
    ∀ i j, (p (ρ i)).val+1 ≤ width k (ρ j)

noncomputable def fiberCount {k : ℕ} (σ : Perm k) (headPattern : Fin 3 → ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : Perm (2*k+4) =>
    Traversal k p ∧ EmptyDescentTops k p ∧ ¬ BoardContains (combinedPattern headPattern σ) p)).card

end Prove2MeBursteinFerrersRefutation


