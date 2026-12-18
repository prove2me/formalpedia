-- Prove2me | solution 1 for IntersubjGPT.example_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:31:14.558808+00:00
-- url     : https://prove2.me/submissions/de7631a8-904f-437f-865f-0f7ab8611003

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_78.hex_63.Def_IntersubjGPT_GPTSystem
import Definitions.hex_30.hex_6b.Def_IntersubjGPT_Examples
import Theorems.hex_a0.hex_5d.Thm_IntersubjGPT_example_4

open IntersubjGPT

local notation "DS" => directSumState squareState ex4State

private lemma e5_aff (a : Fin 3 → ℝ) (b : Fin 5 → ℝ) (f : DS → ℝ)
    (hf : ∀ p : DS, f p = ∑ j, a j * (p : (Fin 3 → ℝ) × (Fin 5 → ℝ)).1 j +
      ∑ k, b k * (p : (Fin 3 → ℝ) × (Fin 5 → ℝ)).2 k) : IsAffineOn DS f := by
  intro s t r θ _ _ hr
  rw [hf, hf, hf, hr]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three, Fin.sum_univ_five]
  ring

/-- Points of the direct sum. -/
private lemma e5_rep (p : DS) : ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ ∃ s₁ ∈ squareState, ∃ s₂ ∈ ex4State,
    (p : (Fin 3 → ℝ) × (Fin 5 → ℝ)) = (l • s₁, (1 - l) • s₂) := p.2

private lemma e5_sq (s : Fin 3 → ℝ) (hs : s ∈ squareState) :
    -1 ≤ s 0 ∧ s 0 ≤ 1 ∧ -1 ≤ s 1 ∧ s 1 ≤ 1 ∧ s 2 = 1 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  rw [h5] at h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4, h5⟩

/-- The linear formula of the direct sum measurement, with square part given by
`(c₀ + c₁ x₁ + c₂ x₂, c₀ - c₁ x₁ - c₂ x₂)`. -/
private noncomputable def e5L (c₀ c₁ c₂ : ℝ) : Fin 2 ⊕ Fin 4 → DS → ℝ
  | Sum.inl x => fun p => if x = 0 then
      c₀ * (p : (Fin 3 → ℝ) × (Fin 5 → ℝ)).1 2 + c₁ * (p : (Fin 3 → ℝ) × (Fin 5 → ℝ)).1 0 +
        c₂ * (p : (Fin 3 → ℝ) × (Fin 5 → ℝ)).1 1
    else c₀ * (p : (Fin 3 → ℝ) × (Fin 5 → ℝ)).1 2 - c₁ * (p : (Fin 3 → ℝ) × (Fin 5 → ℝ)).1 0 -
        c₂ * (p : (Fin 3 → ℝ) × (Fin 5 → ℝ)).1 1
  | Sum.inr i => fun p => (p : (Fin 3 → ℝ) × (Fin 5 → ℝ)).2 (Fin.castSucc i)

private lemma e5L_aff (c₀ c₁ c₂ : ℝ) (z : Fin 2 ⊕ Fin 4) : IsAffineOn DS (e5L c₀ c₁ c₂ z) := by
  rcases z with x | i
  · fin_cases x
    · refine e5_aff ![c₁, c₂, c₀] 0 _ fun p => ?_
      simp [e5L, Fin.sum_univ_three]; ring
    · refine e5_aff ![-c₁, -c₂, c₀] 0 _ fun p => ?_
      simp [e5L, Fin.sum_univ_three]; ring
  · refine e5_aff 0 (fun k => if k = Fin.castSucc i then 1 else 0) _ fun p => ?_
    simp [e5L]

/-- Values of the formula at a represented point. -/
private lemma e5L_inl0 (c₀ c₁ c₂ l : ℝ) (s₁ : Fin 3 → ℝ) (s₂ : Fin 5 → ℝ) (p : DS)
    (hp : (p : (Fin 3 → ℝ) × (Fin 5 → ℝ)) = (l • s₁, (1 - l) • s₂)) :
    e5L c₀ c₁ c₂ (Sum.inl 0) p = l * (c₀ * s₁ 2 + c₁ * s₁ 0 + c₂ * s₁ 1) := by
  simp only [e5L, if_true, hp, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]; ring

private lemma e5L_inl1 (c₀ c₁ c₂ l : ℝ) (s₁ : Fin 3 → ℝ) (s₂ : Fin 5 → ℝ) (p : DS)
    (hp : (p : (Fin 3 → ℝ) × (Fin 5 → ℝ)) = (l • s₁, (1 - l) • s₂)) :
    e5L c₀ c₁ c₂ (Sum.inl 1) p = l * (c₀ * s₁ 2 - c₁ * s₁ 0 - c₂ * s₁ 1) := by
  simp only [e5L, hp, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
  simp; ring

private lemma e5L_inr (c₀ c₁ c₂ l : ℝ) (s₁ : Fin 3 → ℝ) (s₂ : Fin 5 → ℝ) (p : DS)
    (hp : (p : (Fin 3 → ℝ) × (Fin 5 → ℝ)) = (l • s₁, (1 - l) • s₂)) (i : Fin 4) :
    e5L c₀ c₁ c₂ (Sum.inr i) p = (1 - l) * s₂ (Fin.castSucc i) := by
  simp only [e5L, hp, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]

/-- The formula is a measurement when the square part is one. -/
private lemma e5L_meas (c₀ c₁ c₂ : ℝ) (hc : |c₁| + |c₂| ≤ c₀) (hc1 : 2 * c₀ = 1) :
    e5L c₀ c₁ c₂ ∈ Meas (effects DS) 1 (Fin 2 ⊕ Fin 4) := by
  have hbd : ∀ s₁ ∈ squareState, |c₁ * s₁ 0 + c₂ * s₁ 1| ≤ c₀ := by
    intro s₁ hs₁
    obtain ⟨h1, h2, h3, h4, _⟩ := e5_sq s₁ hs₁
    have a0 : |s₁ 0| ≤ 1 := abs_le.mpr ⟨h1, h2⟩
    have a1 : |s₁ 1| ≤ 1 := abs_le.mpr ⟨h3, h4⟩
    calc |c₁ * s₁ 0 + c₂ * s₁ 1| ≤ |c₁ * s₁ 0| + |c₂ * s₁ 1| := abs_add_le _ _
      _ = |c₁| * |s₁ 0| + |c₂| * |s₁ 1| := by rw [abs_mul, abs_mul]
      _ ≤ |c₁| * 1 + |c₂| * 1 := by
          gcongr
      _ ≤ c₀ := by linarith
  have hsum : ∀ p : DS, ∑ z, e5L c₀ c₁ c₂ z p = 1 := by
    intro p
    obtain ⟨l, hl0, hl1, s₁, hs₁, s₂, hs₂, hp⟩ := e5_rep p
    rw [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_four, e5L_inl0 c₀ c₁ c₂ l s₁ s₂ p hp,
      e5L_inl1 c₀ c₁ c₂ l s₁ s₂ p hp]
    simp only [e5L_inr c₀ c₁ c₂ l s₁ s₂ p hp]
    obtain ⟨_, _, _, _, h5⟩ := e5_sq s₁ hs₁
    have h4 := hs₂.2.2.2
    have c0 : (Fin.castSucc (0 : Fin 4)) = (0 : Fin 5) := rfl
    have c1 : (Fin.castSucc (1 : Fin 4)) = (1 : Fin 5) := rfl
    have c2 : (Fin.castSucc (2 : Fin 4)) = (2 : Fin 5) := rfl
    have c3 : (Fin.castSucc (3 : Fin 4)) = (3 : Fin 5) := rfl
    rw [c0, c1, c2, c3, h5]
    linear_combination (1 - l) * h4 + l * hc1
  have hnn : ∀ z p, 0 ≤ e5L c₀ c₁ c₂ z p := by
    intro z p
    obtain ⟨l, hl0, hl1, s₁, hs₁, s₂, hs₂, hp⟩ := e5_rep p
    have hb := hbd s₁ hs₁
    obtain ⟨_, _, _, _, h5⟩ := e5_sq s₁ hs₁
    rcases z with x | i
    · fin_cases x
      · show 0 ≤ e5L c₀ c₁ c₂ (Sum.inl 0) p
        rw [e5L_inl0 c₀ c₁ c₂ l s₁ s₂ p hp, h5]
        have := (abs_le.mp hb).1
        nlinarith
      · show 0 ≤ e5L c₀ c₁ c₂ (Sum.inl 1) p
        rw [e5L_inl1 c₀ c₁ c₂ l s₁ s₂ p hp, h5]
        have := (abs_le.mp hb).2
        nlinarith
    · rw [e5L_inr c₀ c₁ c₂ l s₁ s₂ p hp]
      exact mul_nonneg (by linarith) (hs₂.1 _)
  refine ⟨fun z => ⟨e5L_aff c₀ c₁ c₂ z, fun p => hnn z p, fun p => ?_⟩, ?_⟩
  · show e5L c₀ c₁ c₂ z p ≤ 1
    rw [← hsum p]
    exact Finset.single_le_sum (f := fun z => e5L c₀ c₁ c₂ z p) (fun z _ => hnn z p)
      (Finset.mem_univ z)
  · funext p
    simp only [Finset.sum_apply, Pi.one_apply]
    exact hsum p

private lemma ex3_mem (s : squareState) :
    -(s : Fin 3 → ℝ) 2 ≤ (s : Fin 3 → ℝ) 0 ∧ (s : Fin 3 → ℝ) 0 ≤ (s : Fin 3 → ℝ) 2 ∧
      -(s : Fin 3 → ℝ) 2 ≤ (s : Fin 3 → ℝ) 1 ∧ (s : Fin 3 → ℝ) 1 ≤ (s : Fin 3 → ℝ) 2 ∧
      (s : Fin 3 → ℝ) 2 = 1 := s.2

private lemma ex3_A0 (s : squareState) :
    squareA 0 s = (2 * (s : Fin 3 → ℝ) 2 + (s : Fin 3 → ℝ) 0 + (s : Fin 3 → ℝ) 1) / 4 := by
  simp [squareA, mixture, squareB, squareC]
  ring

private lemma ex3_A1 (s : squareState) :
    squareA 1 s = (2 * (s : Fin 3 → ℝ) 2 - (s : Fin 3 → ℝ) 0 - (s : Fin 3 → ℝ) 1) / 4 := by
  simp [squareA, mixture, squareB, squareC]
  ring

private lemma ex3_sharp (e : squareState → ℝ) (he : e ∈ effects squareState)
    (h0 : e ≤ squareA 0) (h1 : e ≤ squareA 1) : ∀ s, e s = 0 := by
  obtain ⟨haff, hnn, _⟩ := he
  let pmm : squareState := ⟨![-1, -1, 1], by simp [squareState]⟩
  let ppp : squareState := ⟨![1, 1, 1], by simp [squareState]⟩
  have hmm : e pmm = 0 := by
    refine le_antisymm ?_ (hnn pmm)
    have := h0 pmm
    rw [ex3_A0] at this
    have h' : (2 * (pmm : Fin 3 → ℝ) 2 + (pmm : Fin 3 → ℝ) 0 + (pmm : Fin 3 → ℝ) 1) / 4 = 0 := by
      simp [pmm]; norm_num
    linarith
  have hpp : e ppp = 0 := by
    refine le_antisymm ?_ (hnn ppp)
    have := h1 ppp
    rw [ex3_A1] at this
    have h' : (2 * (ppp : Fin 3 → ℝ) 2 - (ppp : Fin 3 → ℝ) 0 - (ppp : Fin 3 → ℝ) 1) / 4 = 0 := by
      simp [ppp]; norm_num
    linarith
  intro s
  obtain ⟨x, hx⟩ := s
  obtain ⟨hx1, hx2, hx3, hx4, hx5⟩ := hx
  have hs'mem : (![x 1, x 0, x 2] : Fin 3 → ℝ) ∈ squareState := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
  have hmmem : (![(x 0 + x 1) / 2, (x 0 + x 1) / 2, 1] : Fin 3 → ℝ) ∈ squareState := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
  let s' : squareState := ⟨![x 1, x 0, x 2], hs'mem⟩
  let m : squareState := ⟨![(x 0 + x 1) / 2, (x 0 + x 1) / 2, 1], hmmem⟩
  have hm1 : e m = ((2 + x 0 + x 1) / 4) * e ppp + (1 - (2 + x 0 + x 1) / 4) * e pmm := by
    refine haff ppp pmm m _ (by linarith) (by linarith) ?_
    funext i
    fin_cases i <;> simp [m, ppp, pmm] <;> ring
  have hm2 : e m = (1 / 2) * e ⟨x, ⟨hx1, hx2, hx3, hx4, hx5⟩⟩ + (1 - 1 / 2) * e s' := by
    refine haff _ s' m (1 / 2) (by norm_num) (by norm_num) ?_
    funext i
    fin_cases i <;> simp [m, s'] <;> linarith
  rw [hpp, hmm] at hm1
  have h3 := hnn ⟨x, ⟨hx1, hx2, hx3, hx4, hx5⟩⟩
  have h4 := hnn s'
  simp only [Pi.zero_apply] at h3 h4
  linarith


theorem solution :
    (∃ C : Fin 2 ⊕ Fin 4 → directSumState squareState ex4State → ℝ,
        IsDirectSumMeasurement squareA ex4A C) ∧
      ∀ C : Fin 2 ⊕ Fin 4 → directSumState squareState ex4State → ℝ,
        IsDirectSumMeasurement squareA ex4A C →
          C ∈ Meas (effects (directSumState squareState ex4State)) 1 (Fin 2 ⊕ Fin 4) ∧
          IsElementwiseSharp (effects (directSumState squareState ex4State)) 1 C ∧
          C ∉ Set.extremePoints ℝ
            (Meas (effects (directSumState squareState ex4State)) 1 (Fin 2 ⊕ Fin 4)) ∧
          ¬ IsCompletelyIntersubjective (effects (directSumState squareState ex4State)) 1 C := by
  set C0 := e5L (1 / 2) (1 / 4) (1 / 4) with hC0def
  have hsqA0 : ∀ s : squareState, squareA 0 s =
      1 / 2 * (s : Fin 3 → ℝ) 2 + 1 / 4 * (s : Fin 3 → ℝ) 0 + 1 / 4 * (s : Fin 3 → ℝ) 1 := by
    intro s; rw [ex3_A0]; ring
  have hsqA1 : ∀ s : squareState, squareA 1 s =
      1 / 2 * (s : Fin 3 → ℝ) 2 - 1 / 4 * (s : Fin 3 → ℝ) 0 - 1 / 4 * (s : Fin 3 → ℝ) 1 := by
    intro s; rw [ex3_A1]; ring
  have hds : IsDirectSumMeasurement squareA ex4A C0 := by
    intro l s₁ s₂ h hl0 hl1
    refine ⟨fun x => ?_, fun y => ?_⟩
    · obtain rfl | rfl : x = 0 ∨ x = 1 := by fin_cases x <;> simp
      · rw [hC0def, e5L_inl0 _ _ _ l s₁ s₂ ⟨_, h⟩ rfl, hsqA0]
      · rw [hC0def, e5L_inl1 _ _ _ l s₁ s₂ ⟨_, h⟩ rfl, hsqA1]
    · rw [hC0def, e5L_inr _ _ _ l s₁ s₂ ⟨_, h⟩ rfl]
      rfl
  refine ⟨⟨C0, hds⟩, fun C hC => ?_⟩
  have hCeq : C = C0 := by
    funext z p
    obtain ⟨l, hl0, hl1, s₁, hs₁, s₂, hs₂, hp⟩ := e5_rep p
    have hmem : ((l • s₁, (1 - l) • s₂) : (Fin 3 → ℝ) × (Fin 5 → ℝ)) ∈ DS := hp ▸ p.2
    have hpe : p = ⟨_, hmem⟩ := Subtype.ext hp
    obtain ⟨h1, h2⟩ := hC l ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ hmem hl0 hl1
    obtain ⟨h1', h2'⟩ := hds l ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ hmem hl0 hl1
    rw [hpe]
    rcases z with x | i
    · rw [h1 x, h1' x]
    · rw [h2 i, h2' i]
  subst hCeq
  -- the two faces
  have hs1mem : (![1, 1, 1] : Fin 3 → ℝ) ∈ squareState := by simp [squareState]
  have hs2mem : (![1, 0, 0, 0, 0] : Fin 5 → ℝ) ∈ ex4State := by
    refine ⟨fun i => ?_, ?_, ?_, ?_⟩ <;> (try fin_cases i) <;> simp
  let ι₁ : squareState → DS := fun s => ⟨((s : Fin 3 → ℝ), 0),
    ⟨1, zero_le_one, le_refl _, s, s.2, _, hs2mem, by simp⟩⟩
  let ι₂ : ex4State → DS := fun s => ⟨(0, (s : Fin 5 → ℝ)),
    ⟨0, le_refl _, zero_le_one, _, hs1mem, s, s.2, by simp⟩⟩
  have hdec : ∀ p : DS, ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ ∃ s₁ : squareState, ∃ s₂ : ex4State,
      (p : (Fin 3 → ℝ) × (Fin 5 → ℝ)) =
        l • ((ι₁ s₁ : DS) : (Fin 3 → ℝ) × (Fin 5 → ℝ)) +
          (1 - l) • ((ι₂ s₂ : DS) : (Fin 3 → ℝ) × (Fin 5 → ℝ)) := by
    intro p
    obtain ⟨l, hl0, hl1, s₁, hs₁, s₂, hs₂, hp⟩ := e5_rep p
    refine ⟨l, hl0, hl1, ⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩, ?_⟩
    rw [hp]
    ext <;> simp [ι₁, ι₂]
  have hface : ∀ (b : DS → ℝ), b ∈ effects DS →
      (fun s => b (ι₁ s)) ∈ effects squareState ∧ (fun s => b (ι₂ s)) ∈ effects ex4State := by
    intro b hb
    refine ⟨⟨fun s t r θ h0 h1 hr => ?_, fun s => hb.2.1 _, fun s => hb.2.2 _⟩,
      ⟨fun s t r θ h0 h1 hr => ?_, fun s => hb.2.1 _, fun s => hb.2.2 _⟩⟩
    · refine hb.1 (ι₁ s) (ι₁ t) (ι₁ r) θ h0 h1 ?_
      simp only [ι₁]
      ext j <;> simp [hr]
    · refine hb.1 (ι₂ s) (ι₂ t) (ι₂ r) θ h0 h1 ?_
      simp only [ι₂]
      ext j <;> simp [hr]
  have hzero_of : ∀ (b : DS → ℝ), b ∈ effects DS → (∀ s, b (ι₁ s) = 0) →
      (∀ s, b (ι₂ s) = 0) → ∀ p, b p = 0 := by
    intro b hb h1 h2 p
    obtain ⟨l, hl0, hl1, s₁, s₂, hp⟩ := hdec p
    rw [hb.1 (ι₁ s₁) (ι₂ s₂) p l hl0 hl1 hp, h1, h2]
    ring
  have v1l0 : ∀ s, C0 (Sum.inl 0) (ι₁ s) = squareA 0 s := by
    intro s; rw [hC0def, hsqA0]; simp [e5L, ι₁]; try ring
  have v1l1 : ∀ s, C0 (Sum.inl 1) (ι₁ s) = squareA 1 s := by
    intro s; rw [hC0def, hsqA1]; simp [e5L, ι₁]; try ring
  have v2l : ∀ x s, C0 (Sum.inl x) (ι₂ s) = 0 := by
    intro x s
    obtain rfl | rfl : x = 0 ∨ x = 1 := by fin_cases x <;> simp
    · simp [hC0def, e5L, ι₂]
    · simp [hC0def, e5L, ι₂]
  have v1r : ∀ i s, C0 (Sum.inr i) (ι₁ s) = 0 := by
    intro i s; simp [hC0def, e5L, ι₁]
  have v2r : ∀ i s, C0 (Sum.inr i) (ι₂ s) = ex4A i s := by
    intro i s; simp [hC0def, e5L, ι₂, ex4A]
  have hsqsum : ∀ s : squareState, squareA 0 s + squareA 1 s = 1 := by
    intro s
    rw [hsqA0, hsqA1]
    have := (ex3_mem s).2.2.2.2
    rw [this]; ring
  have hC0meas : C0 ∈ Meas (effects DS) 1 (Fin 2 ⊕ Fin 4) :=
    e5L_meas (1 / 2) (1 / 4) (1 / 4) (by rw [abs_of_pos (by norm_num : (0:ℝ) < 1 / 4)]; norm_num)
      (by norm_num)
  refine ⟨hC0meas, ?_, ?_, ?_⟩
  · -- elementwise sharp
    intro z x x' hxx' b hb hbx hbx'
    have key : b ≤ C0 z ∧ b ≤ 1 - C0 z := by
      fin_cases x <;> fin_cases x'
      · exact absurd rfl hxx'
      · exact ⟨hbx, hbx'⟩
      · exact ⟨hbx', hbx⟩
      · exact absurd rfl hxx'
    obtain ⟨hle1, hle2⟩ := key
    obtain ⟨hb1, hb2⟩ := hface b hb
    have hz : ∀ p, b p = 0 := by
      rcases z with x | i
      · refine hzero_of b hb ?_ ?_
        · obtain rfl | rfl : x = 0 ∨ x = 1 := by fin_cases x <;> simp
          · refine ex3_sharp _ hb1 (fun s => ?_) (fun s => ?_)
            · have := hle1 (ι₁ s); rwa [v1l0] at this
            · have := hle2 (ι₁ s)
              simp only [Pi.sub_apply, Pi.one_apply] at this
              rw [v1l0] at this
              show b (ι₁ s) ≤ squareA 1 s
              linarith [hsqsum s]
          · refine ex3_sharp _ hb1 (fun s => ?_) (fun s => ?_)
            · have := hle2 (ι₁ s)
              simp only [Pi.sub_apply, Pi.one_apply] at this
              rw [v1l1] at this
              show b (ι₁ s) ≤ squareA 0 s
              linarith [hsqsum s]
            · have := hle1 (ι₁ s); rwa [v1l1] at this
        · intro s
          exact le_antisymm (by have := hle1 (ι₂ s); rwa [v2l] at this) (hb.2.1 _)
      · refine hzero_of b hb ?_ ?_
        · intro s
          exact le_antisymm (by have := hle1 (ι₁ s); rwa [v1r] at this) (hb.2.1 _)
        · have hES := (IntersubjGPT.example_4).2.1 i
          have h := hES 0 1 (by decide) _ hb2 (fun s => ?_) (fun s => ?_)
          · intro s
            have := h s
            simp only [sub_self, zero_smul, Pi.zero_apply] at this
            exact le_antisymm this (hb.2.1 _)
          · have := hle1 (ι₂ s); rw [v2r] at this; simpa using this
          · have := hle2 (ι₂ s)
            simp only [Pi.sub_apply, Pi.one_apply] at this
            rw [v2r] at this
            simpa using this
    intro p
    simp [hz p]
  · -- not extremal
    intro hext
    have hB : e5L (1 / 2) (1 / 2) 0 ∈ Meas (effects DS) 1 (Fin 2 ⊕ Fin 4) :=
      e5L_meas _ _ _ (by norm_num) (by norm_num)
    have hC : e5L (1 / 2) 0 (1 / 2) ∈ Meas (effects DS) 1 (Fin 2 ⊕ Fin 4) :=
      e5L_meas _ _ _ (by norm_num) (by norm_num)
    have hseg : C0 ∈ openSegment ℝ (e5L (1 / 2) (1 / 2) 0) (e5L (1 / 2) 0 (1 / 2)) := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      funext z p
      rcases z with x | i
      · obtain rfl | rfl : x = 0 ∨ x = 1 := by fin_cases x <;> simp
        · simp [hC0def, e5L]; ring
        · simp [hC0def, e5L]; ring
      · simp [hC0def, e5L]; ring
    have h := hext.2 hB hC hseg
    have hq : (![1, -1, 1] : Fin 3 → ℝ) ∈ squareState := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> norm_num
    have := congrFun (congrFun h (Sum.inl 0)) (ι₁ ⟨_, hq⟩)
    simp [hC0def, e5L, ι₁] at this
    try norm_num at this
  · -- not completely intersubjective: merge outcomes as `(square, a₁ + a₄)` versus `a₂ + a₃`
    intro hCIS
    let π : Fin 2 ⊕ Fin 4 → Fin 2 := Sum.elim (fun _ => 0) ![0, 1, 1, 0]
    let F : Fin 2 → DS → ℝ := fun y => ∑ z ∈ Finset.univ.filter (fun z => π z = y), C0 z
    have hcg : IsCoarseGraining C0 F := ⟨π, fun y => rfl⟩
    have hF0 : ∀ p : DS, F 0 p = (p : (Fin 3 → ℝ) × (Fin 5 → ℝ)).1 2 +
        (p : (Fin 3 → ℝ) × (Fin 5 → ℝ)).2 0 + (p : (Fin 3 → ℝ) × (Fin 5 → ℝ)).2 3 := by
      intro p
      simp only [F, Finset.sum_apply, Finset.sum_filter, Fintype.sum_sum_type, Fin.sum_univ_two,
        Fin.sum_univ_four]
      simp [π, hC0def, e5L]
      ring
    have hF1 : ∀ p : DS, F 1 p = (p : (Fin 3 → ℝ) × (Fin 5 → ℝ)).2 1 +
        (p : (Fin 3 → ℝ) × (Fin 5 → ℝ)).2 2 := by
      intro p
      simp only [F, Finset.sum_apply, Finset.sum_filter, Fintype.sum_sum_type, Fin.sum_univ_two,
        Fin.sum_univ_four]
      simp [π, hC0def, e5L]
    have hrep2 : ∀ p : DS, ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ ∃ s₂ ∈ ex4State,
        (p : (Fin 3 → ℝ) × (Fin 5 → ℝ)).1 2 = l ∧
          ∀ k, (p : (Fin 3 → ℝ) × (Fin 5 → ℝ)).2 k = (1 - l) * s₂ k := by
      intro p
      obtain ⟨l, hl0, hl1, s₁, hs₁, s₂, hs₂, hp⟩ := e5_rep p
      refine ⟨l, hl0, hl1, s₂, hs₂, ?_, fun k => ?_⟩
      · rw [hp]; simp [(e5_sq s₁ hs₁).2.2.2.2]
      · rw [hp]; simp
    let x4 : DS → ℝ := fun p => (p : (Fin 3 → ℝ) × (Fin 5 → ℝ)).2 4
    have hF0aff : IsAffineOn DS (F 0) :=
      e5_aff ![0, 0, 1] ![1, 0, 0, 1, 0] _ fun p => by
        rw [hF0]; simp [Fin.sum_univ_three, Fin.sum_univ_five]; ring
    have hF1aff : IsAffineOn DS (F 1) :=
      e5_aff 0 ![0, 1, 1, 0, 0] _ fun p => by
        rw [hF1]; simp [Fin.sum_univ_five]
    have hx4aff : IsAffineOn DS x4 :=
      e5_aff 0 ![0, 0, 0, 0, 1] _ fun p => by simp [x4, Fin.sum_univ_five]
    have hF0x : IsAffineOn DS (fun p => F 0 p - x4 p) :=
      e5_aff ![0, 0, 1] ![1, 0, 0, 1, -1] _ fun p => by
        rw [hF0]; simp [x4, Fin.sum_univ_three, Fin.sum_univ_five]; ring
    have hF1x : IsAffineOn DS (fun p => F 1 p - x4 p) :=
      e5_aff 0 ![0, 1, 1, 0, -1] _ fun p => by
        rw [hF1]; simp [x4, Fin.sum_univ_five]; ring
    -- pointwise bounds
    have hb : ∀ p : DS, 0 ≤ x4 p ∧ x4 p ≤ F 0 p ∧ x4 p ≤ F 1 p ∧ F 0 p + F 1 p = 1 ∧
        0 ≤ F 1 p := by
      intro p
      obtain ⟨l, hl0, hl1, s₂, ⟨h0, h1, h2, h3⟩, e2, ek⟩ := hrep2 p
      rw [hF0, hF1]
      simp only [x4]
      rw [e2, ek 0, ek 1, ek 2, ek 3, ek 4]
      have := h0 0; have := h0 1; have := h0 2; have := h0 3; have := h0 4
      have hl : 0 ≤ 1 - l := by linarith
      refine ⟨by positivity, ?_, ?_, ?_, by positivity⟩
      · nlinarith [mul_le_mul_of_nonneg_left h1 hl]
      · nlinarith [mul_le_mul_of_nonneg_left h2 hl]
      · linear_combination (1 - l) * h3
    let D : Fin 2 × Fin 2 → DS → ℝ := fun q =>
      if q.1 = q.2 then (if q.1 = 0 then fun p => F 0 p - x4 p else fun p => F 1 p - x4 p)
      else x4
    have hFmeas : F ∈ Meas (effects DS) 1 (Fin 2) := by
      refine ⟨fun y => ?_, ?_⟩
      · obtain rfl | rfl : y = 0 ∨ y = 1 := by fin_cases y <;> simp
        · refine ⟨hF0aff, fun p => ?_, fun p => ?_⟩
          · obtain ⟨a, b, _, _, _⟩ := hb p; show 0 ≤ F 0 p; linarith
          · obtain ⟨_, _, _, d, e⟩ := hb p; show F 0 p ≤ 1; linarith
        · refine ⟨hF1aff, fun p => (hb p).2.2.2.2, fun p => ?_⟩
          obtain ⟨a, b, _, d, _⟩ := hb p; show F 1 p ≤ 1; linarith
      · funext p
        simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.one_apply]
        exact (hb p).2.2.2.1
    have hD : D ∈ JM (effects DS) 1 F F := by
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · rintro ⟨i, j⟩
        fin_cases i <;> fin_cases j
        · refine ⟨hF0x, fun p => ?_, fun p => ?_⟩
          · obtain ⟨a, b, c, d, e⟩ := hb p; show 0 ≤ F 0 p - x4 p; linarith
          · obtain ⟨a, b, c, d, e⟩ := hb p; show F 0 p - x4 p ≤ 1; linarith
        · refine ⟨hx4aff, fun p => (hb p).1, fun p => ?_⟩
          obtain ⟨a, b, c, d, e⟩ := hb p; show x4 p ≤ 1; linarith
        · refine ⟨hx4aff, fun p => (hb p).1, fun p => ?_⟩
          obtain ⟨a, b, c, d, e⟩ := hb p; show x4 p ≤ 1; linarith
        · refine ⟨hF1x, fun p => ?_, fun p => ?_⟩
          · obtain ⟨a, b, c, d, e⟩ := hb p; show 0 ≤ F 1 p - x4 p; linarith
          · obtain ⟨a, b, c, d, e⟩ := hb p; show F 1 p - x4 p ≤ 1; linarith
      · funext p
        simp only [Finset.sum_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.one_apply]
        simp only [D]
        simp
        linarith [(hb p).2.2.2.1]
      · intro x
        funext p
        obtain rfl | rfl : x = 0 ∨ x = 1 := by fin_cases x <;> simp
        · simp [D, Fin.sum_univ_two]
        · simp [D, Fin.sum_univ_two]
      · intro y
        funext p
        obtain rfl | rfl : y = 0 ∨ y = 1 := by fin_cases y <;> simp
        · simp [D, Fin.sum_univ_two]
        · simp [D, Fin.sum_univ_two]
    have ht : (![1 / 2, 1 / 2, 0, 0, 1 / 2] : Fin 5 → ℝ) ∈ ex4State := by
      refine ⟨fun i => ?_, ?_, ?_, ?_⟩ <;> (try fin_cases i) <;> simp <;> norm_num
    have h := hCIS (Fin 2) F hFmeas hcg D hD (ι₂ ⟨_, ht⟩)
    simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_apply,
      Fin.sum_univ_two] at h
    simp only [D] at h
    simp at h
    rw [hF0, hF1] at h
    simp [x4, ι₂] at h
    norm_num at h
