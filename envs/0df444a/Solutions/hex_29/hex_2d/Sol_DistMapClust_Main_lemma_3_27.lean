-- Prove2me | solution 1 for DistMapClust.Main.lemma_3_27
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T00:23:16.432552+00:00
-- url     : https://prove2.me/submissions/b5af3fea-423a-4e25-99b7-22ce5005296a

import Mathlib
import Definitions.hex_98.hex_11.Def_DistMapClust_Main_Norms

open DistMapClust.Main

theorem solution {d n : ℕ} (ε : ℝ) (hε : 0 < ε)
    (f : Mat d n → ℝ) (hf : IsMonotoneMatrixNorm f) (hcs : IsColumnSymmetric f)
    (M₁ M₂ : Mat d n) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (A : Finset (Fin n)) (N : Fin n → Finset (Fin n))
    (h1 : ∀ i ∈ A, ∀ r, M₂ r i ≤ M₁ r i)
    (h2 : ∀ i' ∉ A, N i' ⊆ A ∧ 1 / ε ≤ ((N i').card : ℝ) ∧ ∀ i ∈ N i', ∀ r, M₂ r i' ≤ M₁ r i)
    (h3 : ∀ i ∈ A, ∀ i' ∉ A, ∀ i'' ∉ A, i ∈ N i' → i ∈ N i'' → i' = i'') :
    f M₂ ≤ (1 + ε) * f M₁ := by
  classical
  obtain ⟨h0, -, hhom, hadd, hmono⟩ := hf
  set t : ℕ := ⌈1 / ε⌉₊ with ht
  have htpos : (1 : ℝ) ≤ t := by
    have : (0:ℝ) < t := by
      rw [ht]; exact_mod_cast Nat.ceil_pos.mpr (by positivity)
    have h' : (1:ℕ) ≤ t := by exact_mod_cast (show (0:ℕ) < t by exact_mod_cast this)
    exact_mod_cast h'
  have hcard : ∀ i' ∉ A, t ≤ (N i').card := by
    intro i' hi'
    exact Nat.ceil_le.mpr (h2 i' hi').2.1
  -- embeddings
  have hex : ∀ i', ∃ g : Fin t → Fin n, i' ∉ A → (Function.Injective g ∧ ∀ j, g j ∈ N i') := by
    intro i'
    by_cases hi : i' ∈ A
    · exact ⟨fun _ => i', fun h => absurd hi h⟩
    · have : Fintype.card (Fin t) ≤ Fintype.card (N i') := by
        simpa using hcard i' hi
      obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le this
      refine ⟨fun j => (emb j : Fin n), fun _ => ⟨?_, fun j => (emb j).2⟩⟩
      intro a b hab
      exact emb.injective (Subtype.ext hab)
  choose e he using hex
  -- the involutions
  let g : Fin t → Fin n → Fin n := fun j x =>
    if x ∉ A then e x j else if h : ∃ i' ∉ A, e i' j = x then Classical.choose h else x
  have hgA : ∀ j x, x ∈ A → (∃ i' ∉ A, e i' j = x) → g j x ∉ A := by
    intro j x hx h
    simp only [g, hx, not_true_eq_false, if_false, dif_pos h]
    exact (Classical.choose_spec h).1
  have hinv : ∀ j, Function.Involutive (g j) := by
    intro j x
    by_cases hx : x ∈ A
    · by_cases h : ∃ i' ∉ A, e i' j = x
      · have hc := Classical.choose_spec h
        have hgx : g j x = Classical.choose h := by
          simp only [g, hx, not_true_eq_false, if_false, dif_pos h]
        rw [hgx]
        simp only [g, hc.1, not_false_eq_true, if_true]
        exact hc.2
      · have hgx : g j x = x := by
          simp only [g, hx, not_true_eq_false, if_false, dif_neg h]
        rw [hgx, hgx]
    · have hgx : g j x = e x j := by simp only [g, hx, not_false_eq_true, if_true]
      have hmem : e x j ∈ N x := ((he x hx).2 j)
      have hA : e x j ∈ A := (h2 x hx).1 hmem
      have h : ∃ i' ∉ A, e i' j = e x j := ⟨x, hx, rfl⟩
      rw [hgx]
      have hc := Classical.choose_spec h
      have hgy : g j (e x j) = Classical.choose h := by
        simp only [g, hA, not_true_eq_false, if_false, dif_pos h]
      rw [hgy]
      have hmem' : e x j ∈ N (Classical.choose h) := by
        have h4 := (he _ hc.1).2 j
        rw [hc.2] at h4; exact h4
      exact h3 (e x j) hA _ hc.1 x hx hmem' hmem
  let π : Fin t → Equiv.Perm (Fin n) := fun j => (hinv j).toPerm
  let P : Fin t → Mat d n := fun j r x => M₁ r (g j x)
  have hP : ∀ j, f (P j) = f M₁ := fun j => hcs M₁ hM₁ (π j)
  let F : (Fin d × Fin n → ℝ) → ℝ := fun v => f (fun i j => v (i, j))
  let toV : Mat d n → (Fin d × Fin n → ℝ) := fun M p => M p.1 p.2
  have hFV : ∀ M, F (toV M) = f M := fun M => rfl
  have hVnn : ∀ M : Mat d n, 0 ≤ M → 0 ≤ toV M := fun M hM p => hM p.1 p.2
  have hPnn : ∀ j, 0 ≤ P j := fun j r x => hM₁ r (g j x)
  -- subadditivity over a finset sum
  have hsum : ∀ s : Finset (Fin t), 0 ≤ ∑ j ∈ s, toV (P j) ∧
      F (∑ j ∈ s, toV (P j)) ≤ ∑ j ∈ s, F (toV (P j)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, le_refl, true_and]
      have := hhom 0 0 le_rfl le_rfl
      simp only [zero_smul, zero_mul] at this
      exact this.le
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      refine ⟨add_nonneg (hVnn _ (hPnn a)) ih.1, ?_⟩
      calc F (toV (P a) + ∑ j ∈ s, toV (P j)) ≤ F (toV (P a)) + F (∑ j ∈ s, toV (P j)) :=
            hadd _ _ (hVnn _ (hPnn a)) ih.1
        _ ≤ _ := by linarith [ih.2]
  obtain ⟨hSnn, hSle⟩ := hsum Finset.univ
  -- entrywise bound
  have hentry : (t : ℝ) • toV M₂ ≤ toV M₁ + ∑ j, toV (P j) := by
    intro p
    obtain ⟨r, x⟩ := p
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Finset.sum_apply, toV, P]
    by_cases hx : x ∈ A
    · -- at most one bad j
      set S := Finset.univ.filter (fun j : Fin t => ∃ i' ∉ A, e i' j = x) with hS
      have hS1 : S.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        obtain ⟨i1, hi1, he1⟩ := ha
        obtain ⟨i2, hi2, he2⟩ := hb
        have m1 : x ∈ N i1 := he1 ▸ (he i1 hi1).2 a
        have m2 : x ∈ N i2 := he2 ▸ (he i2 hi2).2 b
        have := h3 x hx i1 hi1 i2 hi2 m1 m2
        subst this
        exact (he i1 hi1).1 (he1.trans he2.symm)
      have hj : ∀ j, M₂ r x - (if j ∈ S then M₂ r x else 0) ≤ M₁ r (g j x) := by
        intro j
        by_cases hjS : j ∈ S
        · simp only [hjS, if_true, sub_self]; exact hM₁ r _
        · have hjS' : ¬ ∃ i' ∉ A, e i' j = x := by
            simpa [hS] using hjS
          have : g j x = x := by
            simp only [g, hx, not_true_eq_false, if_false, dif_neg hjS']
          simp only [hjS, if_false, sub_zero, this]
          exact h1 x hx r
      have hsumj := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hj j)
      have hA1 : ∑ j, (M₂ r x - (if j ∈ S then M₂ r x else 0)) = t * M₂ r x - S.card * M₂ r x := by
        rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
      rw [hA1] at hsumj
      have hS1' : (S.card : ℝ) ≤ 1 := by exact_mod_cast hS1
      have h2nn : 0 ≤ M₂ r x := hM₂ r x
      have h11 := h1 x hx r
      nlinarith
    · have hj : ∀ j, M₂ r x ≤ M₁ r (g j x) := by
        intro j
        have hgx : g j x = e x j := by simp only [g, hx, not_false_eq_true, if_true]
        rw [hgx]
        exact (h2 x hx).2.2 _ ((he x hx).2 j) r
      have hsumj := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hj j)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsumj
      have : 0 ≤ M₁ r x := hM₁ r x
      show (t:ℝ) * M₂ r x ≤ M₁ r x + ∑ j, M₁ r (g j x)
      linarith
  have hmain : (t : ℝ) * f M₂ ≤ (t + 1) * f M₁ := by
    have e1 : F ((t : ℝ) • toV M₂) = t * f M₂ := hhom _ _ (by positivity) (hVnn _ hM₂)
    have e2 : F ((t : ℝ) • toV M₂) ≤ F (toV M₁ + ∑ j, toV (P j)) := hmono _ _ (smul_nonneg (by positivity) (hVnn _ hM₂)) hentry
    have e3 : F (toV M₁ + ∑ j, toV (P j)) ≤ F (toV M₁) + F (∑ j, toV (P j)) :=
      hadd _ _ (hVnn _ hM₁) hSnn
    have e4 : ∑ j, F (toV (P j)) = t * f M₁ := by
      simp only [hFV, hP, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [e1] at e2
    rw [hFV] at e3
    linarith
  have hf1 : 0 ≤ f M₁ := h0 _ (hVnn _ hM₁)
  have hinvt : 1 / (t : ℝ) ≤ ε := by
    rw [div_le_iff₀ (by linarith)]
    have := Nat.le_ceil (1 / ε)
    rw [← ht] at this
    have := (div_le_iff₀ hε).mp this
    linarith
  have : f M₂ ≤ (1 + 1 / t) * f M₁ := by
    have htp : (0:ℝ) < t := by linarith
    rw [show (1 + 1/(t:ℝ)) * f M₁ = ((t+1) * f M₁)/t by field_simp, le_div_iff₀ htp]
    linarith
  nlinarith
