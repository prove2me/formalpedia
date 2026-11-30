-- Prove2me | solution 1 for CoCoNet.proposition_2
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T06:32:15.943374+00:00
-- url     : https://prove2.me/submissions/77eca982-828c-46c0-b23e-640fe1451ce0

import Mathlib

open Filter

private lemma antitone_off_diag {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (hdec : ∀ (x : Fin n → ℝ) (i j : Fin n), j ≠ i →
      Antitone fun t : ℝ => f (Function.update x j t) i)
    (i : Fin n) {u v : Fin n → ℝ} (hui : u i = v i) (huv : ∀ j, j ≠ i → u j ≤ v j) :
    f v i ≤ f u i := by
  have hgen : ∀ s : Finset (Fin n), ∀ u v : Fin n → ℝ,
      (∀ j, j ∉ s → u j = v j) → (∀ j ∈ s, j ≠ i ∧ u j ≤ v j) → f v i ≤ f u i := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro u v hout _
      have heq : u = v := funext fun j => hout j (Finset.notMem_empty j)
      rw [heq]
    | @insert a s ha ih =>
      intro u v hout hin
      have ha_mem : a ∈ insert a s := Finset.mem_insert_self a s
      have ha_ne : a ≠ i := (hin a ha_mem).1
      have ha_le : u a ≤ v a := (hin a ha_mem).2
      let w : Fin n → ℝ := Function.update u a (v a)
      have hw1 : f w i ≤ f u i := by
        have hanti := hdec u i a ha_ne ha_le
        simpa [w] using hanti
      have hw2 : f v i ≤ f w i := by
        refine ih w v ?_ ?_
        · intro j hj
          by_cases hja : j = a
          · subst hja; simp [w]
          · have hj' : j ∉ insert a s := by simp [hj, hja]
            simp [w, hja, hout j hj']
        · intro j hj
          have hja : j ≠ a := fun h => ha (h ▸ hj)
          have hmem := hin j (Finset.mem_insert_of_mem hj)
          refine ⟨hmem.1, ?_⟩
          simpa [w, hja] using hmem.2
      exact hw2.trans hw1
  refine hgen (Finset.univ.erase i) u v ?_ ?_
  · intro j hj
    have hji : j = i := by
      by_contra hne
      exact hj (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
    rw [hji, hui]
  · intro j hj
    have hne := (Finset.mem_erase.mp hj).1
    exact ⟨hne, huv j hne⟩

theorem solution {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (hf : Continuous f)
    (hinc : ∀ (x : Fin n → ℝ) (i : Fin n), Monotone fun t : ℝ => f (Function.update x i t) i)
    (hdec : ∀ (x : Fin n → ℝ) (i j : Fin n), j ≠ i →
      Antitone fun t : ℝ => f (Function.update x j t) i)
    (htop : ∀ i, Tendsto (fun t : ℝ => f (fun _ => t) i) atTop atTop)
    (hbot : ∀ i, Tendsto (fun t : ℝ => f (fun _ => -t) i) atTop atBot) :
    Function.Surjective f := by
  have _ := hinc
  intro y
  have hM₁ : ∀ i, ∃ M₁ : ℝ, ∀ t ≥ M₁, y i ≤ f (fun _ => t) i := fun i =>
    eventually_atTop.mp ((htop i).eventually (eventually_ge_atTop (y i)))
  have hM₂ : ∀ i, ∃ M₂ : ℝ, ∀ t ≥ M₂, f (fun _ => -t) i ≤ y i := fun i =>
    eventually_atTop.mp ((hbot i).eventually (eventually_le_atBot (y i)))
  let b : Fin n → ℝ := fun j => max 0 (max (Classical.choose (hM₁ j)) (Classical.choose (hM₂ j)))
  let M : ℝ := ∑ i : Fin n, b i
  have hb_nn : ∀ j ∈ Finset.univ, 0 ≤ b j := fun j _ => le_max_left _ _
  have hM_nn : 0 ≤ M := Finset.sum_nonneg hb_nn
  have hM_top : ∀ i, y i ≤ f (fun _ => M) i := fun i => by
    apply Classical.choose_spec (hM₁ i)
    calc Classical.choose (hM₁ i) ≤ max (Classical.choose (hM₁ i)) (Classical.choose (hM₂ i)) :=
          le_max_left _ _
      _ ≤ b i := le_max_right _ _
      _ ≤ M := Finset.single_le_sum hb_nn (Finset.mem_univ i)
  have hM_bot : ∀ i, f (fun _ => -M) i ≤ y i := fun i => by
    apply Classical.choose_spec (hM₂ i)
    calc Classical.choose (hM₂ i) ≤ max (Classical.choose (hM₁ i)) (Classical.choose (hM₂ i)) :=
          le_max_right _ _
      _ ≤ b i := le_max_right _ _
      _ ≤ M := Finset.single_le_sum hb_nn (Finset.mem_univ i)
  let S : Set (Fin n → ℝ) := {x | (∀ i, -M ≤ x i ∧ x i ≤ M) ∧ ∀ i, f x i ≤ y i}
  have hbot_mem : (fun _ : Fin n => -M) ∈ S :=
    ⟨fun _ => ⟨le_rfl, by linarith⟩, hM_bot⟩
  let A : Fin n → Set ℝ := fun i => (fun x : Fin n → ℝ => x i) '' S
  have hA_ne : ∀ i, (A i).Nonempty := fun i => ⟨-M, _, hbot_mem, rfl⟩
  have hA_bdd : ∀ i, BddAbove (A i) := fun i => ⟨M, by rintro _ ⟨x, hx, rfl⟩; exact (hx.1 i).2⟩
  let xStar : Fin n → ℝ := fun i => sSup (A i)
  have hxStar_box : ∀ i, -M ≤ xStar i ∧ xStar i ≤ M := fun i =>
    ⟨le_csSup (hA_bdd i) ⟨_, hbot_mem, rfl⟩, csSup_le (hA_ne i) (by rintro _ ⟨x, hx, rfl⟩; exact (hx.1 i).2)⟩
  have hx_le_xStar : ∀ x ∈ S, ∀ j, x j ≤ xStar j := fun x hx j =>
    le_csSup (hA_bdd j) ⟨x, hx, rfl⟩
  have hxStar_le : ∀ i, f xStar i ≤ y i := by
    intro i
    by_contra hgt
    push Not at hgt
    have hcont : Continuous fun t : ℝ => f (Function.update xStar i t) i :=
      (continuous_apply i).comp (hf.comp (continuous_const.update i continuous_id))
    have hopen : IsOpen ((fun t : ℝ => f (Function.update xStar i t) i) ⁻¹' Set.Ioi (y i)) :=
      isOpen_Ioi.preimage hcont
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hopen (xStar i) (by simpa using hgt)
    obtain ⟨_, ⟨x, hxS, rfl⟩, hx_lt⟩ := exists_lt_of_lt_csSup (hA_ne i) (by linarith : xStar i - δ < xStar i)
    have hx_le : x i ≤ xStar i := hx_le_xStar x hxS i
    have hmem_ball : x i ∈ Metric.ball (xStar i) δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hy_lt : y i < f (Function.update xStar i (x i)) i := hδ_ball hmem_ball
    have hanti := antitone_off_diag f hdec i (by simp : x i = Function.update xStar i (x i) i)
      fun j hj => by simpa [hj] using hx_le_xStar x hxS j
    have hle_y : f x i ≤ y i := hxS.2 i
    linarith
  have hxStar_eq : ∀ i, f xStar i = y i := by
    intro i
    refine le_antisymm (hxStar_le i) ?_
    by_contra hlt
    push Not at hlt
    have hxStar_lt_M : xStar i < M := by
      rcases eq_or_lt_of_le (hxStar_box i).2 with heqM | hltM
      · have hanti := antitone_off_diag f hdec i heqM fun j _ => (hxStar_box j).2
        have htop_i := hM_top i
        linarith
      · exact hltM
    have hcont : Continuous fun t : ℝ => f (Function.update xStar i t) i :=
      (continuous_apply i).comp (hf.comp (continuous_const.update i continuous_id))
    have hopen : IsOpen ((fun t : ℝ => f (Function.update xStar i t) i) ⁻¹' Set.Iio (y i)) :=
      isOpen_Iio.preimage hcont
    obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.isOpen_iff.mp hopen (xStar i) (by simpa using hlt)
    let δ : ℝ := min (ε / 2) (M - xStar i)
    have hδ_pos : 0 < δ := lt_min (half_pos hε_pos) (sub_pos.mpr hxStar_lt_M)
    let x' : Fin n → ℝ := Function.update xStar i (xStar i + δ)
    have hx'_mem : x' ∈ S := by
      refine ⟨?_, ?_⟩
      · intro j
        by_cases hj : j = i
        · subst hj
          simp only [x', Function.update_self]
          exact ⟨by linarith [(hxStar_box j).1], by linarith [min_le_right (ε / 2) (M - xStar j)]⟩
        · simpa [x', hj] using hxStar_box j
      · intro k
        by_cases hk : k = i
        · subst hk
          have hmem : xStar k + δ ∈ Metric.ball (xStar k) ε := by
            rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
            linarith [min_le_left (ε / 2) (M - xStar k)]
          exact (show f x' k < y k from hε_ball hmem).le
        · have hle : xStar i ≤ xStar i + δ := le_add_of_nonneg_right hδ_pos.le
          have hanti := hdec xStar k i (Ne.symm hk) hle
          have hanti' : f x' k ≤ f xStar k := by simpa [x'] using hanti
          exact hanti'.trans (hxStar_le k)
    have hsup_le : xStar i + δ ≤ xStar i := le_csSup (hA_bdd i) ⟨x', hx'_mem, by simp [x']⟩
    linarith
  exact ⟨xStar, funext hxStar_eq⟩
