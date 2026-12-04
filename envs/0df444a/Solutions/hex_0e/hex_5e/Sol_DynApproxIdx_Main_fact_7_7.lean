-- Prove2me | solution 1 for DynApproxIdx.Main.fact_7_7
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T15:28:18.522737+00:00
-- url     : https://prove2.me/submissions/14921a6e-3677-4d8c-9894-1415c57e5d18

import Mathlib
import Definitions.hex_ea.hex_a6.Def_PMEdits_Main_Strings
import Definitions.hex_04.hex_74.Def_DynApproxIdx_Main_Strings

open PMEdits.Main DynApproxIdx.Main

theorem fact77_step (X Y : ℤ → ℕ) (u v : ℤ × ℤ) (h : IsStep u v) :
    |(v.2 - v.1) - (u.2 - u.1)| ≤ (stepCost X Y u v : ℤ) := by
  unfold stepCost
  rcases h with h | h | h <;> subst h
  · have : ((u.1 + 1, u.2) : ℤ × ℤ) ≠ (u.1 + 1, u.2 + 1) := by simp
    rw [if_neg this]; simp
  · have : ((u.1, u.2 + 1) : ℤ × ℤ) ≠ (u.1 + 1, u.2 + 1) := by simp
    rw [if_neg this]; simp
  · simp only [if_true]
    have : (u.2 + 1 - (u.1 + 1)) - (u.2 - u.1) = 0 := by ring
    rw [this]; split_ifs <;> simp

theorem fact77_chain (X Y : ℤ → ℕ) :
    ∀ (h : ℤ × ℤ) (t : List (ℤ × ℤ)), List.IsChain IsStep (h :: t) →
      ∀ x ∈ h :: t, |(x.2 - x.1) - (h.2 - h.1)| ≤ (alnCost X Y (h :: t) : ℤ) := by
  intro h t
  induction t generalizing h with
  | nil =>
    intro _ x hx
    simp at hx; subst hx; simp
  | cons h' t ih =>
    intro hc x hx
    rw [List.isChain_cons_cons] at hc
    have hcost : alnCost X Y (h :: h' :: t) = stepCost X Y h h' + alnCost X Y (h' :: t) := by
      simp [alnCost, edges]
    rw [hcost]; push_cast
    rcases List.mem_cons.mp hx with rfl | hx
    · simp; positivity
    · have h1 := ih h' hc.2 x hx
      have h2 := fact77_step X Y h h' hc.1
      calc |(x.2 - x.1) - (h.2 - h.1)|
          = |((x.2 - x.1) - (h'.2 - h'.1)) + ((h'.2 - h'.1) - (h.2 - h.1))| := by ring_nf
        _ ≤ |(x.2 - x.1) - (h'.2 - h'.1)| + |(h'.2 - h'.1) - (h.2 - h.1)| := abs_add_le _ _
        _ ≤ _ := by linarith

theorem solution (X Y : List ℕ) (A : List (ℤ × ℤ)) (d : ℕ)
    (hA : IsAlignment 0 X.length 0 Y.length A) (hd : alnCost (chars X) (chars Y) A = d)
    (i j : ℤ) (hij : AlignMap X Y A i j) :
    |j - i| ≤ (d : ℤ) := by
  obtain ⟨hhead, -, hchain⟩ := hA
  obtain ⟨hmem, -⟩ := hij
  have hi : (i, j) ∈ A := (List.of_mem_zip hmem).1
  cases A with
  | nil => simp at hhead
  | cons h t =>
    simp at hhead; subst hhead
    have := fact77_chain (chars X) (chars Y) (0, 0) t hchain (i, j) hi
    simpa [hd] using this
