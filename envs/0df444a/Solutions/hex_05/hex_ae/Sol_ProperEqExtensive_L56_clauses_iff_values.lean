-- Prove2me | solution 1 for ProperEqExtensive.L56.clauses_iff_values
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:56:15.688768+00:00
-- url     : https://prove2.me/submissions/c85b273d-cca7-4984-9237-6ae04b2ab8a7

import Mathlib
import Definitions.hex_df.hex_cd.Def_ProperEqExtensive_L56Clauses

namespace ProperEqExtensive.L56

open ProperEqExtensive

/-- One step of circuit evaluation. -/
noncomputable def step (inp : ℕ → ℝ) : List ℝ → Gate → List ℝ := fun vals g => vals ++ [g.eval inp vals]

lemma foldl_prefix (inp : ℕ → ℝ) : ∀ (gs : List Gate) (l : List ℝ),
    ∃ t, gs.foldl (step inp) l = l ++ t := by
  intro gs
  induction gs with
  | nil => intro l; exact ⟨[], by simp⟩
  | cons g gs ih =>
    intro l
    obtain ⟨t, ht⟩ := ih (step inp l g)
    refine ⟨[g.eval inp l] ++ t, ?_⟩
    show List.foldl (step inp) (step inp l g) gs = _
    rw [ht]; simp [step]

lemma foldl_length (inp : ℕ → ℝ) : ∀ (gs : List Gate) (l : List ℝ),
    (gs.foldl (step inp) l).length = l.length + gs.length := by
  intro gs
  induction gs with
  | nil => intro l; simp
  | cons g gs ih => intro l; simp [ih, step]; ring

lemma values_eq (C : Circuit) (inp : ℕ → ℝ) : C.values inp = C.gates.foldl (step inp) [] := rfl

lemma getD_prefix {l t : List ℝ} {a : ℕ} (ha : a < l.length) : (l ++ t).getD a 0 = l.getD a 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left ha]

lemma values_getD (gs : List Gate) (inp : ℕ → ℝ) (i : ℕ) (hi : i < gs.length) :
    (gs.foldl (step inp) []).getD i 0 = gs[i].eval inp ((gs.take i).foldl (step inp) []) := by
  have hsplit : gs = gs.take i ++ ([gs[i]] ++ gs.drop (i + 1)) := by
    simp
  conv_lhs => rw [hsplit]
  rw [List.foldl_append, List.foldl_append]
  obtain ⟨t, ht⟩ := foldl_prefix inp (gs.drop (i + 1))
    (List.foldl (step inp) (List.foldl (step inp) [] (List.take i gs)) [gs[i]])
  rw [ht]
  have hlen : (List.foldl (step inp) [] (List.take i gs)).length = i := by
    rw [foldl_length]; simp; omega
  simp only [List.foldl_cons, List.foldl_nil, step]
  rw [List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
  simp [hlen]

lemma take_prefix (gs : List Gate) (inp : ℕ → ℝ) (i a : ℕ) (ha : a < i) (hi : i ≤ gs.length) :
    ((gs.take i).foldl (step inp) []).getD a 0 = (gs.foldl (step inp) []).getD a 0 := by
  have hsplit : gs = gs.take i ++ gs.drop i := by simp
  conv_rhs => rw [hsplit]
  rw [List.foldl_append]
  obtain ⟨t, ht⟩ := foldl_prefix inp (gs.drop i) ((gs.take i).foldl (step inp) [])
  rw [ht, getD_prefix]
  rw [foldl_length]; simp; omega

lemma clause_iff (inp y : ℕ → ℝ) (i : ℕ) (L : List ℝ) (g : Gate)
    (hL : ∀ a ∈ g.args, L.getD a 0 = y a) : g.clause inp y i ↔ y i = g.eval inp L := by
  cases g with
  | input k => simp [Gate.clause, Gate.eval]
  | const q => simp [Gate.clause, Gate.eval]
  | add a b =>
    simp only [Gate.args, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hL
    simp only [Gate.clause, Gate.eval, hL a (Or.inl rfl), hL b (Or.inr rfl)]
  | sub a b =>
    simp only [Gate.args, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hL
    simp only [Gate.clause, Gate.eval, hL a (Or.inl rfl), hL b (Or.inr rfl)]
  | mul a b =>
    simp only [Gate.args, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hL
    simp only [Gate.clause, Gate.eval, hL a (Or.inl rfl), hL b (Or.inr rfl)]
  | max a b =>
    simp only [Gate.args, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hL
    simp only [Gate.clause, Gate.eval, hL a (Or.inl rfl), hL b (Or.inr rfl)]
    constructor
    · rintro ⟨h1, h2⟩
      rcases le_total (y b) (y a) with h | h
      · rw [h1 h, max_eq_left h]
      · rw [h2 h, max_eq_right h]
    · intro h
      exact ⟨fun h' => by rw [h, max_eq_left h'], fun h' => by rw [h, max_eq_right h']⟩
  | min a b =>
    simp only [Gate.args, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hL
    simp only [Gate.clause, Gate.eval, hL a (Or.inl rfl), hL b (Or.inr rfl)]
    constructor
    · rintro ⟨h1, h2⟩
      rcases le_total (y b) (y a) with h | h
      · rw [h1 h, min_eq_right h]
      · rw [h2 h, min_eq_left h]
    · intro h
      exact ⟨fun h' => by rw [h, min_eq_right h'], fun h' => by rw [h, min_eq_left h']⟩

theorem clauses_iff_values' (C : Circuit) (hC : C.WellFormed) (inp y : ℕ → ℝ) :
    C.Clauses inp y ↔ ∀ i, i < C.gates.length → y i = (C.values inp).getD i 0 := by
  rw [values_eq]
  constructor
  · intro hcl i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      have hargs := (hC.1 i hi).2
      rw [values_getD _ _ _ hi]
      refine (clause_iff inp y i _ _ ?_).1 (hcl i hi)
      intro a ha
      have hai := hargs a ha
      rw [take_prefix _ _ _ _ hai hi.le, ih a hai (by omega)]
  · intro hv i hi
    have hargs := (hC.1 i hi).2
    refine (clause_iff inp y i ((C.gates.take i).foldl (step inp) []) _ ?_).2 ?_
    · intro a ha
      have hai := hargs a ha
      rw [take_prefix _ _ _ _ hai hi.le, hv a (by omega)]
    · rw [hv i hi, values_getD _ _ _ hi]

end ProperEqExtensive.L56

open ProperEqExtensive in
theorem solution (C : Circuit) (hC : C.WellFormed) (inp y : ℕ → ℝ) :
    C.Clauses inp y ↔ ∀ i, i < C.gates.length → y i = (C.values inp).getD i 0 :=
  ProperEqExtensive.L56.clauses_iff_values' C hC inp y
