-- Prove2me | solution 1 for FoundationsML.MultiClass.gaussian_complexity_data_dependent_bound_measurable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:03:04.716155+00:00
-- url     : https://prove2.me/submissions/d7746800-22ef-4975-9909-639239321ffd

import Mathlib
import Theorems.hex_8f.hex_1d.Thm_FoundationsML_MultiClass_rademacher_bound_empirical_measurable_suprema
import Theorems.hex_31.hex_ed.Thm_FoundationsML_MultiClass_gaussian_complexity_multiclass_structural_lemma
import Theorems.hex_cf.hex_39.Thm_FoundationsML_MultiClass_empirical_rademacher_le_sqrt_pi_div_two_gaussian

open MeasureTheory ProbabilityTheory Finset

namespace T2Aux

lemma sSup_scale {α : Type} (G : Set α) (Φ Ψ : α → ℝ) (k : ℝ) (hk : 0 ≤ k)
    (h : ∀ g ∈ G, Ψ g = k * Φ g) :
    sSup (Ψ '' G) = k * sSup (Φ '' G) := by
  have e : Ψ '' G = (fun x => k • x) '' (Φ '' G) := by
    rw [Set.image_image]; exact Set.image_congr fun g hg => by rw [h g hg, smul_eq_mul]
  rw [e, Set.image_smul, Real.sSup_smul_of_nonneg hk, smul_eq_mul]

lemma marg {n c : ℕ} (F : (Fin n → ℝ) → ℝ) :
    ∫ ω, F (fun i => ω (Sum.inl i)) ∂(Measure.pi fun _ : Fin n ⊕ (Fin n × Fin c) => gaussianReal 0 1)
      = ∫ g, F g ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
  have hmp := measurePreserving_sumPiEquivProdPi
    (fun _ : Fin n ⊕ (Fin n × Fin c) => gaussianReal 0 1)
  have h1 := hmp.integral_comp' (fun p => F p.1)
  have e : ∫ ω, F (fun i => ω (Sum.inl i)) ∂(Measure.pi fun _ : Fin n ⊕ (Fin n × Fin c) => gaussianReal 0 1)
      = ∫ ω, (fun p : (Fin n → ℝ) × (Fin n × Fin c → ℝ) => F p.1)
          (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ (Fin n × Fin c) => ℝ) ω)
          ∂(Measure.pi fun _ : Fin n ⊕ (Fin n × Fin c) => gaussianReal 0 1) := rfl
  rw [e, h1, integral_fun_fst]; simp
  
/-- Per-sample bound: empirical Rademacher complexity of the loss class via finite subfamilies. -/
lemma erc_le {X : Type} {n c : ℕ} (hn : 1 ≤ n)
    (H : Set (X → Fin c → ℝ)) (hH : H.Nonempty) (Ψ : Fin c → (Fin c → ℝ) → ℝ)
    (L1 L2 : ℝ) (hL1 : 0 ≤ L1) (hL2 : 0 ≤ L2)
    (hΨ : ∀ y u v, |Ψ y u - Ψ y v| ≤ L1 * Real.sqrt (∑ j, (u j - v j) ^ 2) + L2 * |u y - v y|)
    (BΨ : ℝ) (hb : ∀ h ∈ H, ∀ x y, Ψ y (h x) ∈ Set.Icc 0 BΨ)
    (S : Fin n → X × Fin c) (M : ℝ)
    (hM : ∀ (T : Type) [Fintype T] [Nonempty T] (h : T → X → Fin c → ℝ), (∀ t, h t ∈ H) →
      L1 * ∫ ω, Finset.univ.sup' Finset.univ_nonempty
          (fun t => ∑ i, ∑ j, ω (Sum.inr (i, j)) * h t (S i).1 j)
          ∂(Measure.pi fun _ : Fin n ⊕ (Fin n × Fin c) => gaussianReal 0 1) +
      L2 * ∫ ω, Finset.univ.sup' Finset.univ_nonempty
          (fun t => ∑ i, ω (Sum.inl i) * h t (S i).1 (S i).2)
          ∂(Measure.pi fun _ : Fin n ⊕ (Fin n × Fin c) => gaussianReal 0 1) ≤ M) :
    FoundationsML.MultiClass.EmpiricalRademacherComplexity
      ((fun h : X → Fin c → ℝ => fun z : X × Fin c => Ψ z.2 (h z.1)) '' H) S ≤
      Real.sqrt Real.pi / n * M := by
  classical
  set ℓ : (X → Fin c → ℝ) → (X × Fin c → ℝ) := fun h z => Ψ z.2 (h z.1) with hℓ
  set G := ℓ '' H
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  let φ : (Fin n → Bool) → (X × Fin c → ℝ) → ℝ := fun σ g =>
    (1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * g (S i)
  have hbdd : ∀ σ, BddAbove (φ σ '' G) := by
    intro σ; refine ⟨BΨ, ?_⟩
    rintro _ ⟨_, ⟨h, hh, rfl⟩, rfl⟩
    have : ∀ i, (if σ i then (1 : ℝ) else -1) * ℓ h (S i) ≤ BΨ := by
      intro i; obtain ⟨h0, h1⟩ := hb h hh (S i).1 (S i).2
      simp only [hℓ]; split_ifs <;> linarith
    calc φ σ (ℓ h) ≤ (1 / (n : ℝ)) * ∑ _i : Fin n, BΨ :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => this i) (by positivity)
      _ = BΨ := by simp; field_simp
  have hne : ∀ σ, (φ σ '' G).Nonempty := fun σ => (hH.image ℓ).image _
  refine le_of_forall_pos_lt_add fun η hη => ?_
  have hch : ∀ σ, ∃ h ∈ H, sSup (φ σ '' G) - η < φ σ (ℓ h) := by
    intro σ
    obtain ⟨_, ⟨_, ⟨h, hh, rfl⟩, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (hne σ)
      (show sSup (φ σ '' G) - η < sSup (φ σ '' G) by linarith)
    exact ⟨h, hh, hlt⟩
  choose hs hsH hslt using hch
  set GT : Finset (X × Fin c → ℝ) := univ.image (fun σ => ℓ (hs σ)) with hGT
  have hGTne : GT.Nonempty := univ_nonempty.image _
  -- ERC G < ERC GT + η
  have h1 : FoundationsML.MultiClass.EmpiricalRademacherComplexity G S <
      FoundationsML.MultiClass.EmpiricalRademacherComplexity (↑GT : Set (X × Fin c → ℝ)) S + η := by
    unfold FoundationsML.MultiClass.EmpiricalRademacherComplexity
    have hlow : ∀ σ : Fin n → Bool, sSup (φ σ '' G) - η <
        sSup (φ σ '' (↑GT : Set (X × Fin c → ℝ))) := by
      intro σ
      refine (hslt σ).trans_le (le_csSup ((GT.finite_toSet.image _).bddAbove) ?_)
      exact ⟨ℓ (hs σ), by simp [hGT], rfl⟩
    have hsum := sum_lt_sum_of_nonempty univ_nonempty fun σ (_ : σ ∈ univ) => hlow σ
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin] at hsum
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    have : (1 / (2 : ℝ) ^ n) * ∑ σ, sSup (φ σ '' G) - η <
        (1 / (2 : ℝ) ^ n) * ∑ σ, sSup (φ σ '' (↑GT : Set (X × Fin c → ℝ))) := by
      have := mul_lt_mul_of_pos_left hsum (by positivity : (0 : ℝ) < 1 / 2 ^ n)
      rw [mul_sub, nsmul_eq_mul] at this
      push_cast at this
      have e : 1 / (2 : ℝ) ^ n * (2 ^ n * η) = η := by field_simp
      linarith
    simp only [φ] at this
    linarith
  -- Rademacher ≤ Gaussian
  have h2 := FoundationsML.MultiClass.empirical_rademacher_le_sqrt_pi_div_two_gaussian n (by omega) S
    GT hGTne
  have hint : ∀ g : Fin n → ℝ, GT.sup' hGTne (fun f => (1 / (n : ℝ)) * ∑ i, g i * f (S i)) =
      (1 / (n : ℝ)) * univ.sup' univ_nonempty
        (fun σ => ∑ i, g i * Ψ (S i).2 (hs σ (S i).1)) := by
    intro g
    rw [mul₀_sup' (by positivity)]
    apply le_antisymm
    · refine sup'_le _ _ fun f hf => ?_
      rw [hGT, mem_image] at hf
      obtain ⟨σ, -, rfl⟩ := hf
      exact le_sup' (fun σ => 1 / (n : ℝ) * ∑ i, g i * Ψ (S i).2 (hs σ (S i).1)) (mem_univ σ)
    · refine sup'_le _ _ fun σ _ => ?_
      exact le_sup' (fun f => 1 / (n : ℝ) * ∑ i, g i * f (S i))
        (show ℓ (hs σ) ∈ GT by rw [hGT]; exact mem_image_of_mem _ (mem_univ σ))
  simp_rw [hint, integral_const_mul] at h2
  rw [← marg (c := c)] at h2
  have h3 := FoundationsML.MultiClass.gaussian_complexity_multiclass_structural_lemma n c
    (fun i => (S i).1) hs (fun i => Ψ (S i).2) (fun i => (S i).2) L1 L2 hL1 hL2
    (fun i u v => hΨ (S i).2 u v)
  have h4 := hM (Fin n → Bool) hs hsH
  have hsq : Real.sqrt (Real.pi / 2) * Real.sqrt 2 = Real.sqrt Real.pi := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp
  set I0 := ∫ ω, univ.sup' univ_nonempty (fun σ => ∑ i, ω (Sum.inl i) * Ψ (S i).2 (hs σ (S i).1))
    ∂(Measure.pi fun _ : Fin n ⊕ (Fin n × Fin c) => gaussianReal 0 1)
  have h5 : I0 ≤ Real.sqrt 2 * M := by
    refine h3.trans ?_
    have := mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg 2)
    linarith
  have h6 : FoundationsML.MultiClass.EmpiricalRademacherComplexity (↑GT : Set (X × Fin c → ℝ)) S ≤
      Real.sqrt Real.pi / n * M := by
    refine h2.trans ?_
    calc Real.sqrt (Real.pi / 2) * (1 / (n : ℝ) * I0) ≤
        Real.sqrt (Real.pi / 2) * (1 / (n : ℝ) * (Real.sqrt 2 * M)) := by gcongr
      _ = Real.sqrt Real.pi / n * M := by rw [← hsq]; field_simp
  linarith

end T2Aux

open T2Aux

theorem solution {X : Type} [MeasurableSpace X] {n c : ℕ} (hn : 1 ≤ n)
    (D : Measure (X × Fin c)) [IsProbabilityMeasure D]
    (H : Set (X → Fin c → ℝ)) (hH : H.Nonempty) (Ψ : Fin c → (Fin c → ℝ) → ℝ)
    (L1 L2 : ℝ) (hL1 : 0 ≤ L1) (hL2 : 0 ≤ L2)
    (hΨ : ∀ y u v, |Ψ y u - Ψ y v| ≤ L1 * Real.sqrt (∑ j, (u j - v j) ^ 2) + L2 * |u y - v y|)
    (BΨ : ℝ) (hBΨ : 0 < BΨ) (hb : ∀ h ∈ H, ∀ x y, Ψ y (h x) ∈ Set.Icc 0 BΨ)
    (hm : ∀ h ∈ H, Measurable (fun z : X × Fin c => Ψ z.2 (h z.1)))
    (hΦ : Measurable (fun S : Fin n → X × Fin c =>
      sSup ((fun h : X → Fin c → ℝ => (∫ z, Ψ z.2 (h z.1) ∂D) -
        (1 / (n : ℝ)) * ∑ i, Ψ (S i).2 (h (S i).1)) '' H)))
    (hghost : Measurable (fun W : (Fin n → X × Fin c) × (Fin n → X × Fin c) =>
      sSup ((fun h : X → Fin c → ℝ => (1 / (n : ℝ)) *
        ∑ i, (Ψ (W.2 i).2 (h (W.2 i).1) - Ψ (W.1 i).2 (h (W.1 i).1))) '' H)))
    (hrad : ∀ σ : Fin n → Bool, Measurable (fun S : Fin n → X × Fin c =>
      sSup ((fun h : X → Fin c → ℝ => (1 / (n : ℝ)) *
        ∑ i, (if σ i then (1 : ℝ) else -1) * Ψ (S i).2 (h (S i).1)) '' H)))
    (M : (Fin n → X × Fin c) → ℝ)
    (hM : ∀ (S : Fin n → X × Fin c) (T : Type) [Fintype T] [Nonempty T] (h : T → X → Fin c → ℝ),
      (∀ t, h t ∈ H) →
      L1 * ∫ ω, Finset.univ.sup' Finset.univ_nonempty
          (fun t => ∑ i, ∑ j, ω (Sum.inr (i, j)) * h t (S i).1 j)
          ∂(Measure.pi fun _ : Fin n ⊕ (Fin n × Fin c) => gaussianReal 0 1) +
      L2 * ∫ ω, Finset.univ.sup' Finset.univ_nonempty
          (fun t => ∑ i, ω (Sum.inl i) * h t (S i).1 (S i).2)
          ∂(Measure.pi fun _ : Fin n ⊕ (Fin n × Fin c) => gaussianReal 0 1) ≤ M S)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ (Measure.pi (fun _ : Fin n => D)
      {S : Fin n → X × Fin c | ∀ h ∈ H, (∫ z, Ψ z.2 (h z.1) ∂D) -
        (1 / (n : ℝ)) * ∑ i, Ψ (S i).2 (h (S i).1) -
        3 * BΨ * Real.sqrt (Real.log (2 / δ) / (2 * n)) ≤
        2 * Real.sqrt Real.pi / n * M S}).toReal := by
  classical
  have hn0 : 0 < n := hn
  set k : ℝ := 1 / BΨ with hk
  have hk0 : 0 < k := by positivity
  let sc : (X → Fin c → ℝ) → (X × Fin c → ℝ) := fun h z => k * Ψ z.2 (h z.1)
  set G' := sc '' H with hG'
  have hΦ' : Measurable (fun S : Fin n → X × Fin c =>
      sSup ((fun g : X × Fin c → ℝ => (∫ z, g z ∂D) - (1 / (n : ℝ)) * ∑ i, g (S i)) '' G')) := by
    have : ∀ S : Fin n → X × Fin c,
        sSup ((fun g : X × Fin c → ℝ => (∫ z, g z ∂D) - (1 / (n : ℝ)) * ∑ i, g (S i)) '' G')
        = k * sSup ((fun h : X → Fin c → ℝ => (∫ z, Ψ z.2 (h z.1) ∂D) -
            (1 / (n : ℝ)) * ∑ i, Ψ (S i).2 (h (S i).1)) '' H) := by
      intro S; rw [hG', Set.image_image]
      exact sSup_scale H _ _ k hk0.le fun g _ => by
        simp only [sc, integral_const_mul, ← mul_sum]; ring
    simp_rw [this]; exact hΦ.const_mul k
  have hghost' : Measurable (fun W : (Fin n → X × Fin c) × (Fin n → X × Fin c) =>
      sSup ((fun g : X × Fin c → ℝ => (1 / (n : ℝ)) * ∑ i, (g (W.2 i) - g (W.1 i))) '' G')) := by
    have : ∀ W : (Fin n → X × Fin c) × (Fin n → X × Fin c),
        sSup ((fun g : X × Fin c → ℝ => (1 / (n : ℝ)) * ∑ i, (g (W.2 i) - g (W.1 i))) '' G')
        = k * sSup ((fun h : X → Fin c → ℝ => (1 / (n : ℝ)) *
            ∑ i, (Ψ (W.2 i).2 (h (W.2 i).1) - Ψ (W.1 i).2 (h (W.1 i).1))) '' H) := by
      intro W; rw [hG', Set.image_image]
      exact sSup_scale H _ _ k hk0.le fun g _ => by
        simp only [sc, ← mul_sub, ← mul_sum]; ring
    simp_rw [this]; exact hghost.const_mul k
  have hradeq : ∀ (σ : Fin n → Bool) (S : Fin n → X × Fin c),
      sSup ((fun g : X × Fin c → ℝ => (1 / (n : ℝ)) *
        ∑ i, (if σ i then (1 : ℝ) else -1) * g (S i)) '' G')
      = k * sSup ((fun h : X → Fin c → ℝ => (1 / (n : ℝ)) *
        ∑ i, (if σ i then (1 : ℝ) else -1) * Ψ (S i).2 (h (S i).1)) '' H) := by
    intro σ S; rw [hG', Set.image_image]
    exact sSup_scale H _ _ k hk0.le fun g _ => by
      simp only [sc]
      rw [show ∑ i, (if σ i then (1 : ℝ) else -1) * (k * Ψ (S i).2 (g (S i).1)) =
        k * ∑ i, (if σ i then (1 : ℝ) else -1) * Ψ (S i).2 (g (S i).1) by
          rw [mul_sum]; congr 1; ext i; ring]
      ring
  have hrad' : ∀ σ : Fin n → Bool, Measurable (fun S : Fin n → X × Fin c =>
      sSup ((fun g : X × Fin c → ℝ => (1 / (n : ℝ)) *
        ∑ i, (if σ i then (1 : ℝ) else -1) * g (S i)) '' G')) := by
    intro σ; simp_rw [hradeq σ]; exact (hrad σ).const_mul k
  have hGb' : ∀ g ∈ G', ∀ z, g z ∈ Set.Icc (0 : ℝ) 1 := by
    rintro _ ⟨h, hh, rfl⟩ z
    obtain ⟨h0, h1⟩ := hb h hh z.1 z.2
    simp only [sc, hk, Set.mem_Icc]
    constructor
    · positivity
    · rw [one_div, inv_mul_le_iff₀ hBΨ, mul_one]; exact h1
  have hGm' : ∀ g ∈ G', Measurable g := by
    rintro _ ⟨h, hh, rfl⟩; exact (hm h hh).const_mul k
  have hP := FoundationsML.MultiClass.rademacher_bound_empirical_measurable_suprema D G' hGb' hGm'
    n hn0 hΦ' hghost' hrad' δ hδ hδ1
  refine hP.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_))
  intro S hS h hh
  simp only [Set.mem_ofPred_eq] at hS
  have h1 := hS (sc h) ⟨h, hh, rfl⟩
  set G := (fun h : X → Fin c → ℝ => fun z : X × Fin c => Ψ z.2 (h z.1)) '' H with hG
  have hERC : FoundationsML.MultiClass.EmpiricalRademacherComplexity G' S =
      k * FoundationsML.MultiClass.EmpiricalRademacherComplexity G S := by
    unfold FoundationsML.MultiClass.EmpiricalRademacherComplexity
    simp_rw [hradeq _ S, hG, Set.image_image]; rw [← mul_sum]; ring
  rw [hERC] at h1
  simp only [sc, integral_const_mul, ← mul_sum] at h1
  have hkB : BΨ * k = 1 := by rw [hk]; field_simp
  have h2 : (∫ z, Ψ z.2 (h z.1) ∂D) - (1 / (n : ℝ)) * ∑ i, Ψ (S i).2 (h (S i).1) -
      3 * BΨ * Real.sqrt (Real.log (2 / δ) / (2 * n))
      ≤ 2 * FoundationsML.MultiClass.EmpiricalRademacherComplexity G S := by
    have := mul_le_mul_of_nonneg_left h1 hBΨ.le
    have e1 : BΨ * (k * ∫ z, Ψ z.2 (h z.1) ∂D) = ∫ z, Ψ z.2 (h z.1) ∂D := by
      rw [← mul_assoc, hkB, one_mul]
    have e2 : BΨ * (1 / (n : ℝ) * (k * ∑ i, Ψ (S i).2 (h (S i).1)) +
        2 * (k * FoundationsML.MultiClass.EmpiricalRademacherComplexity G S) +
        3 * Real.sqrt (Real.log (2 / δ) / (2 * n))) =
        1 / (n : ℝ) * ∑ i, Ψ (S i).2 (h (S i).1) +
        2 * FoundationsML.MultiClass.EmpiricalRademacherComplexity G S +
        3 * BΨ * Real.sqrt (Real.log (2 / δ) / (2 * n)) := by
      linear_combination (1 / (n : ℝ) * ∑ i, Ψ (S i).2 (h (S i).1) +
        2 * FoundationsML.MultiClass.EmpiricalRademacherComplexity G S) * hkB
    rw [e1, e2] at this; linarith
  have h3 := erc_le hn H hH Ψ L1 L2 hL1 hL2 hΨ BΨ hb S (M S) (hM S)
  rw [← hG] at h3
  have : 2 * (Real.sqrt Real.pi / n * M S) = 2 * Real.sqrt Real.pi / n * M S := by ring
  linarith
