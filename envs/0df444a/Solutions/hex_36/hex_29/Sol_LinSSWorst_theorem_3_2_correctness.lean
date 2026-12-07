-- Prove2me | solution 1 for LinSSWorst.theorem_3_2_correctness
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T16:37:44.581582+00:00
-- url     : https://prove2.me/submissions/d9019cce-a6ab-44c7-83aa-140ccaaae607

import Mathlib
import Definitions.hex_7e.hex_58.Def_LinSSWorst_Realizes
import Definitions.hex_eb.hex_c3.Def_LinSSWorst_construction31

namespace LinSSWorst

theorem sum_addShare {F : Type*} [Field F] {n : ℕ} (f : (Fin n → Bool) → Bool)
    (L U : Finset (Fin n)) (hUL : U ⊆ L) (hU : U.Nonempty) (s : F) (r : RandIdx L → F) :
    ∑ j ∈ U, addShare F f L U j s r = mask F f L U s r := by
  classical
  set S := ∑ p ∈ Finset.univ.filter (fun p : AddIdx L => p.1.1 = U), r (Sum.inr p) with hS
  let g : Fin n → F := fun j =>
    if h : U ⊆ L ∧ j ∈ U ∧ ∃ k ∈ U, j < k then r (Sum.inr ⟨(U, j), h⟩) else 0
  have hsplit : ∀ j ∈ U, addShare F f L U j s r =
      g j + (if ∃ k ∈ U, j < k then 0 else mask F f L U s r - S) := by
    intro j hj
    by_cases h : ∃ k ∈ U, j < k
    · have h' : U ⊆ L ∧ j ∈ U ∧ ∃ k ∈ U, j < k := ⟨hUL, hj, h⟩
      simp [addShare, g, h']
    · have h' : ¬ (U ⊆ L ∧ j ∈ U ∧ ∃ k ∈ U, j < k) := fun h' => h h'.2.2
      simp only [addShare, g, dif_neg h', if_neg h, zero_add]
      rfl
  have hgS : ∑ j ∈ U, g j = S := by
    rw [hS]
    symm
    refine Finset.sum_bij_ne_zero (fun p _ _ => p.1.2) ?_ ?_ ?_ ?_
    · intro p hp _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have := p.2.2.1
      rw [hp] at this
      exact this
    · intro p hp _ q hq _ hpq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      exact Subtype.ext (Prod.ext (hp.trans hq.symm) hpq)
    · intro j hj hgj
      have h : U ⊆ L ∧ j ∈ U ∧ ∃ k ∈ U, j < k := by
        by_contra h
        exact hgj (by simp only [g, dif_neg h])
      exact ⟨⟨(U, j), h⟩, by simp, by simpa [g, h] using hgj, rfl⟩
    · intro p hp _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have h : U ⊆ L ∧ p.1.2 ∈ U ∧ ∃ k ∈ U, p.1.2 < k := by
        obtain ⟨⟨V, j⟩, h1, h2, h3⟩ := p
        simp only at hp
        subst hp
        exact ⟨h1, h2, h3⟩
      simp only [g, dif_pos h]
      congr 2
      exact Subtype.ext (Prod.ext hp rfl)
  have hmax : ∀ j ∈ U, (¬ ∃ k ∈ U, j < k) ↔ j = U.max' hU := by
    intro j hj
    constructor
    · intro h
      apply le_antisymm (U.le_max' j hj)
      by_contra hlt
      exact h ⟨U.max' hU, U.max'_mem hU, not_le.mp hlt⟩
    · rintro rfl ⟨k, hk, hlt⟩
      exact absurd (U.le_max' k hk) (not_le.mpr hlt)
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hgS]
  have : ∑ j ∈ U, (if ∃ k ∈ U, j < k then (0 : F) else mask F f L U s r - S) =
      ∑ j ∈ U, (if j = U.max' hU then mask F f L U s r - S else 0) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    by_cases h : ∃ k ∈ U, j < k
    · have : j ≠ U.max' hU := fun e => ((hmax j hj).mpr e) h
      rw [if_pos h, if_neg this]
    · rw [if_neg h, if_pos ((hmax j hj).mp h)]
  rw [this, Finset.sum_ite_eq' U (U.max' hU), if_pos (U.max'_mem hU)]
  ring

end LinSSWorst

open LinSSWorst in
theorem solution {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (f : (Fin n → Bool) → Bool) (hf : IsAccessStructure f) (L : Finset (Fin n))
    (hL : L.Nonempty) (hR : Lᶜ.Nonempty) :
    Correct f (construction31 F f L) := by
  classical
  intro x hx
  set U : Finset (Fin n) := Finset.univ.filter (fun j => x j = true ∧ j ∈ L) with hUdef
  have hUL : U ⊆ L := fun j hj => (Finset.mem_filter.mp hj).2.2
  have hxU : ∀ j ∈ U, x j = true := fun j hj => (Finset.mem_filter.mp hj).2.1
  -- the coalition's value of m_U
  let mval : ((j : {j : Fin n // x j = true}) → ShareIdx L j.1 → F) → F := fun v =>
    if hU : U.Nonempty then
      ∑ j ∈ U.attach, v ⟨j.1, hxU j.1 j.2⟩ (Sum.inl ⟨U, hUL, j.2⟩)
    else if h : ∃ i, x i = true ∧ i ∉ L then
      v ⟨h.choose, h.choose_spec.1⟩ (Sum.inr ⟨none, h.choose_spec.2⟩)
    else 0
  -- the coalition's copy of the pad ω_T, when some member of R \ T exists
  let padv : ((j : {j : Fin n // x j = true}) → ShareIdx L j.1 → F) → PadIdx L → F :=
    fun v T =>
      if h : ∃ i, x i = true ∧ i ∉ L ∧ i ∉ T.1 then
        v ⟨h.choose, h.choose_spec.1⟩
          (Sum.inr ⟨some ⟨T.1, T.2, h.choose_spec.2.2⟩, h.choose_spec.2.1⟩)
      else 0
  refine ⟨fun v => mval v - ∑ T : PadIdx L, gamma F f U T.1 * padv v T, ?_⟩
  intro s r
  have hm : mval (view x (construction31 F f L (s, r))) = mask F f L U s r := by
    by_cases hU : U.Nonempty
    · simp only [mval, dif_pos hU]
      rw [← sum_addShare f L U hUL hU s r, ← Finset.sum_attach U]
      rfl
    · have hU0 : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU
      have h : ∃ i, x i = true ∧ i ∉ L := by
        by_contra h
        push Not at h
        have hxb : x = ⊥ := by
          funext i
          cases hxi : x i
          · rfl
          · have hiL := h i hxi
            have : i ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi, hiL⟩
            rw [hU0] at this
            exact absurd this (Finset.notMem_empty _)
        rw [hxb, hf.2] at hx
        exact Bool.false_ne_true hx
      simp only [mval, dif_neg hU, dif_pos h]
      rw [hU0]
      rfl
  have hp : ∀ T : PadIdx L, gamma F f U T.1 * padv (view x (construction31 F f L (s, r))) T =
      gamma F f U T.1 * r (Sum.inl T) := by
    intro T
    by_cases h : ∃ i, x i = true ∧ i ∉ L ∧ i ∉ T.1
    · simp only [padv, dif_pos h]
      rfl
    · have hg : gamma F f U T.1 = 0 := by
        push Not at h
        have hle : x ≤ fun j => decide (j ∈ U ∪ T.1) := by
          intro j
          cases hxj : x j
          · exact Bool.false_le _
          · by_cases hjL : j ∈ L
            · have : j ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxj, hjL⟩
              simp [this]
            · simp [h j hxj hjL]
        have := hf.1 hle
        rw [hx] at this
        have ht : f (fun j => decide (j ∈ U ∪ T.1)) = true := by
          revert this; cases f (fun j => decide (j ∈ U ∪ T.1)) <;> decide
        simp only [gamma, ht, Bool.true_eq_false, if_false]
      rw [hg, zero_mul, zero_mul]
  show mval _ - ∑ T : PadIdx L, gamma F f U T.1 * padv _ T = s
  rw [hm, Finset.sum_congr rfl fun T _ => hp T]
  simp [mask]
