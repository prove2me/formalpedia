-- Prove2me | solution 1 for FoundationsML.MultiClass.schatten_norm_covering_number_data_dependent_bound_measurable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:18:05.364791+00:00
-- url     : https://prove2.me/submissions/f553e046-9726-4ba0-88e1-7f20c6f82175

import Mathlib
import Theorems.hex_cb.hex_1a.Thm_FoundationsML_MultiClass_worst_case_rademacher_bound_from_covering_numbers_sharp
import Theorems.hex_8f.hex_1d.Thm_FoundationsML_MultiClass_rademacher_bound_empirical_measurable_suprema
import Theorems.hex_1f.hex_3c.Thm_FoundationsML_MultiClass_schatten_norm_worst_case_rademacher_complexity_bounds

open MeasureTheory Finset Matrix

namespace C10Aux

lemma rpow_32_nonneg (x : ℝ) : 0 ≤ x ^ (3 / 2 : ℝ) := by
  rcases le_or_gt 0 x with hx | hx
  · exact Real.rpow_nonneg hx _
  · rw [Real.rpow_def_of_neg hx]
    have : Real.cos (3 / 2 * Real.pi) = 0 := by
      rw [show 3 / 2 * Real.pi = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_two,
        neg_zero]
    rw [this, mul_zero]

/-- ERC of a class whose projection on the sample is a single point is `0`. -/
lemma erc_const {Z : Type} {n : ℕ} (G : Set (Z → ℝ)) (hG : G.Nonempty) (S : Fin n → Z) (a : Fin n → ℝ)
    (ha : ∀ g ∈ G, ∀ i, g (S i) = a i) :
    FoundationsML.MultiClass.EmpiricalRademacherComplexity G S = 0 := by
  unfold FoundationsML.MultiClass.EmpiricalRademacherComplexity
  set v : (Fin n → Bool) → ℝ := fun σ => (1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * a i
  have himg : ∀ σ : Fin n → Bool, sSup ((fun g : Z → ℝ =>
      (1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * g (S i)) '' G) = v σ := by
    intro σ
    have : ((fun g : Z → ℝ => (1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * g (S i)) '' G)
        = {v σ} := by
      refine ((hG.image _).subset_singleton_iff).1 ?_
      rintro _ ⟨g, hg, rfl⟩
      simp only [Set.mem_singleton_iff, v, ha g hg]
    rw [this, csSup_singleton]
  simp_rw [himg]
  let neg : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun σ i => !σ i, invFun := fun σ i => !σ i,
      left_inv := fun σ => by funext i; simp, right_inv := fun σ => by funext i; simp }
  have hsum := neg.sum_comp v
  have hneg : ∀ σ, v (neg σ) = - v σ := by
    intro σ; simp only [v, neg, Equiv.coe_fn_mk]
    rw [← mul_neg, ← sum_neg_distrib]; congr 1
    refine sum_congr rfl fun i _ => ?_
    rcases Bool.eq_false_or_eq_true (σ i) with h | h <;> simp [h]
  simp only [hneg, sum_neg_distrib] at hsum
  have : ∑ σ, v σ = 0 := by linarith
  rw [this, mul_zero]

lemma rpow_mono_logb (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) :
    Real.logb 2 x ^ (3 / 2 : ℝ) ≤ Real.logb 2 y ^ (3 / 2 : ℝ) := by
  have hl := Real.logb_le_logb_of_le (b := 2) (by norm_num) hx hxy
  rcases le_or_gt 0 (Real.logb 2 x) with h0 | h0
  · exact Real.rpow_le_rpow h0 hl (by norm_num)
  · rw [show Real.logb 2 x ^ (3 / 2 : ℝ) = 0 by
      rw [Real.rpow_def_of_neg h0]
      have : Real.cos (3 / 2 * Real.pi) = 0 := by
        rw [show 3 / 2 * Real.pi = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
          Real.cos_pi_div_two, neg_zero]
      rw [this, mul_zero]]
    exact rpow_32_nonneg _

/-- Per-sample bound: Theorem 5 (sharp) plus upper/lower bounds on the worst-case complexity. -/
lemma erc_bound {Z : Type} {n c : ℕ} (hn : 1 ≤ n) (hc : 1 ≤ c) (G : Set (Z → ℝ)) (hG : G.Nonempty)
    (S : Fin n → Z) (L R Bh U Lo : ℝ) (hL : 0 < L) (hR : 0 < R) (hBh : 0 ≤ Bh)
    (hBpsi : ∀ g ∈ G, Real.sqrt ((1 / n) * ∑ i, g (S i) ^ 2) ≤ 2 * Real.exp 1 * Bh * n * c * L)
    (hcov : ∀ ε > 4 * L * R, ∃ C : Finset (Fin n → ℝ), ∀ g ∈ G, ∃ v ∈ C, ∀ i, |g (S i) - v i| ≤ ε)
    (hlog : ∀ ε > 4 * L * R, Real.log (sInf {m | ∃ C : Finset (Fin n → ℝ), C.card = m ∧
        ∀ g ∈ G, ∃ v ∈ C, ∀ i, |g (S i) - v i| ≤ ε} : ℕ) ≤
        16 * n * c * L ^ 2 * R ^ 2 / ε ^ 2 * Real.log (2 * Real.exp 1 * Bh * n * c * L / ε))
    (hRU : R ≤ U) (hLoR : Lo ≤ R) (hLo : 0 < Lo) :
    2 * FoundationsML.MultiClass.EmpiricalRademacherComplexity G S ≤
      27 * L * Real.sqrt c * U * (1 + Real.logb 2 (Bh * n * Real.sqrt c / Lo) ^ (3 / 2 : ℝ)) := by
  classical
  set F : Set (Fin n → ℝ) := (fun g : Z → ℝ => fun i => g (S i)) '' G with hF
  have hFne : F.Nonempty := hG.image _
  have hERCF : FoundationsML.MultiClass.EmpiricalRademacherComplexity G S =
      (1 / (2 : ℝ) ^ n) * ∑ σ : Fin n → Bool,
        (⨆ f : F, (1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * (f : Fin n → ℝ) i) := by
    unfold FoundationsML.MultiClass.EmpiricalRademacherComplexity
    congr 1; refine sum_congr rfl fun σ _ => ?_
    rw [show (⨆ f : F, (1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * (f : Fin n → ℝ) i) =
      sSup ((fun f : Fin n → ℝ => (1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * f i) '' F) from
      (sSup_image' (s := F)
        (f := fun f : Fin n → ℝ => (1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * f i)).symm]
    rw [hF, Set.image_image]
  have hT5 := FoundationsML.MultiClass.worst_case_rademacher_bound_from_covering_numbers_sharp hn hc F
    hFne L R Bh hL hR hBh
    (by rintro _ ⟨g, hg, rfl⟩; exact hBpsi g hg)
    (by intro ε hε; obtain ⟨C, hC⟩ := hcov ε hε
        exact ⟨C, by rintro _ ⟨g, hg, rfl⟩; exact hC g hg⟩)
    (by
      dsimp only
      intro ε hε
      simp only [hF, Set.forall_mem_image]
      exact hlog ε hε)
  rw [← hERCF] at hT5
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlog2' : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hst : Real.sqrt (c * Real.log 2) = Real.sqrt c * Real.sqrt (Real.log 2) :=
    Real.sqrt_mul (Nat.cast_nonneg _) _
  have ht : Real.sqrt (Real.log 2) ≤ 27 / 32 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num; linarith
  have hsc : 0 ≤ Real.sqrt (c : ℝ) := Real.sqrt_nonneg _
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  -- log term monotone
  have hX : Real.logb 2 (Bh * n * Real.sqrt c / R) ^ (3 / 2 : ℝ) ≤
      Real.logb 2 (Bh * n * Real.sqrt c / Lo) ^ (3 / 2 : ℝ) := by
    rcases hBh.eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · have hc0 : (0 : ℝ) < Real.sqrt c := Real.sqrt_pos.2 (by exact_mod_cast hc)
      exact rpow_mono_logb _ _ (by positivity)
        (div_le_div_of_nonneg_left (by positivity) hLo hLoR)
  have hX0 := rpow_32_nonneg (Real.logb 2 (Bh * n * Real.sqrt c / R))
  rw [hst] at hT5
  calc 2 * FoundationsML.MultiClass.EmpiricalRademacherComplexity G S
      ≤ 2 * (16 * L * (Real.sqrt c * Real.sqrt (Real.log 2)) * R *
          (1 + Real.logb 2 (Bh * n * Real.sqrt c / R) ^ (3 / 2 : ℝ))) := by linarith
    _ ≤ 27 * L * Real.sqrt c * R * (1 + Real.logb 2 (Bh * n * Real.sqrt c / R) ^ (3 / 2 : ℝ)) := by
        have hA : 0 ≤ L * Real.sqrt c * R *
            (1 + Real.logb 2 (Bh * n * Real.sqrt c / R) ^ (3 / 2 : ℝ)) := by positivity
        nlinarith
    _ ≤ 27 * L * Real.sqrt c * U * (1 + Real.logb 2 (Bh * n * Real.sqrt c / Lo) ^ (3 / 2 : ℝ)) := by
        have hU : 0 < U := hR.trans_le hRU
        exact mul_le_mul (by gcongr) (by linarith) (by linarith) (by positivity)

lemma sSup_scale {α : Type} (G : Set α) (Φ Ψ : α → ℝ) (k : ℝ) (hk : 0 ≤ k)
    (h : ∀ g ∈ G, Ψ g = k * Φ g) :
    sSup (Ψ '' G) = k * sSup (Φ '' G) := by
  have e : Ψ '' G = (fun x => k • x) '' (Φ '' G) := by
    rw [Set.image_image]; exact Set.image_congr fun g hg => by rw [h g hg, smul_eq_mul]
  rw [e, Set.image_smul, Real.sSup_smul_of_nonneg hk, smul_eq_mul]

/-- Eq. (36) for a class of `[0,BΨ]`-valued losses indexed by `H`, with measurable suprema. -/
lemma eq36 {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ} (hn : 1 ≤ n)
    (D : Measure (X × Y)) [IsProbabilityMeasure D] {Θ : Type} (H : Set Θ)
    (ℓ : Θ → X × Y → ℝ) (BΨ : ℝ) (hBΨ : 0 < BΨ) (hb : ∀ h ∈ H, ∀ z, ℓ h z ∈ Set.Icc 0 BΨ)
    (hm : ∀ h ∈ H, Measurable (ℓ h))
    (hΦ : Measurable (fun S : Fin n → X × Y =>
      sSup ((fun h => (∫ z, ℓ h z ∂D) - (1 / (n : ℝ)) * ∑ i, ℓ h (S i)) '' H)))
    (hghost : Measurable (fun W : (Fin n → X × Y) × (Fin n → X × Y) =>
      sSup ((fun h => (1 / (n : ℝ)) * ∑ i, (ℓ h (W.2 i) - ℓ h (W.1 i))) '' H)))
    (hrad : ∀ σ : Fin n → Bool, Measurable (fun S : Fin n → X × Y =>
      sSup ((fun h => (1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * ℓ h (S i)) '' H)))
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ (Measure.pi (fun _ : Fin n => D)
      {S : Fin n → X × Y | ∀ h ∈ H, (∫ z, ℓ h z ∂D) - (1 / (n : ℝ)) * ∑ i, ℓ h (S i) -
        3 * BΨ * Real.sqrt (Real.log (2 / δ) / (2 * n)) ≤
        2 * FoundationsML.MultiClass.EmpiricalRademacherComplexity (ℓ '' H) S}).toReal := by
  classical
  have hn0 : 0 < n := hn
  set k : ℝ := 1 / BΨ with hk
  have hk0 : 0 < k := by positivity
  let sc : Θ → (X × Y → ℝ) := fun h z => k * ℓ h z
  set G' := sc '' H with hG'
  have hΦ' : Measurable (fun S : Fin n → X × Y =>
      sSup ((fun g : X × Y → ℝ => (∫ z, g z ∂D) - (1 / (n : ℝ)) * ∑ i, g (S i)) '' G')) := by
    have : ∀ S : Fin n → X × Y,
        sSup ((fun g : X × Y → ℝ => (∫ z, g z ∂D) - (1 / (n : ℝ)) * ∑ i, g (S i)) '' G')
        = k * sSup ((fun h => (∫ z, ℓ h z ∂D) - (1 / (n : ℝ)) * ∑ i, ℓ h (S i)) '' H) := by
      intro S; rw [hG', Set.image_image]
      exact sSup_scale H _ _ k hk0.le fun g _ => by
        simp only [sc, integral_const_mul, ← mul_sum]; ring
    simp_rw [this]; exact hΦ.const_mul k
  have hghost' : Measurable (fun W : (Fin n → X × Y) × (Fin n → X × Y) =>
      sSup ((fun g : X × Y → ℝ => (1 / (n : ℝ)) * ∑ i, (g (W.2 i) - g (W.1 i))) '' G')) := by
    have : ∀ W : (Fin n → X × Y) × (Fin n → X × Y),
        sSup ((fun g : X × Y → ℝ => (1 / (n : ℝ)) * ∑ i, (g (W.2 i) - g (W.1 i))) '' G')
        = k * sSup ((fun h => (1 / (n : ℝ)) * ∑ i, (ℓ h (W.2 i) - ℓ h (W.1 i))) '' H) := by
      intro W; rw [hG', Set.image_image]
      exact sSup_scale H _ _ k hk0.le fun g _ => by
        simp only [sc, ← mul_sub, ← mul_sum]; ring
    simp_rw [this]; exact hghost.const_mul k
  have hradeq : ∀ (σ : Fin n → Bool) (S : Fin n → X × Y),
      sSup ((fun g : X × Y → ℝ => (1 / (n : ℝ)) *
        ∑ i, (if σ i then (1 : ℝ) else -1) * g (S i)) '' G')
      = k * sSup ((fun h => (1 / (n : ℝ)) *
        ∑ i, (if σ i then (1 : ℝ) else -1) * ℓ h (S i)) '' H) := by
    intro σ S; rw [hG', Set.image_image]
    exact sSup_scale H _ _ k hk0.le fun g _ => by
      simp only [sc]
      rw [show ∑ i, (if σ i then (1 : ℝ) else -1) * (k * ℓ g (S i)) =
        k * ∑ i, (if σ i then (1 : ℝ) else -1) * ℓ g (S i) by
          rw [mul_sum]; congr 1; ext i; ring]
      ring
  have hrad' : ∀ σ : Fin n → Bool, Measurable (fun S : Fin n → X × Y =>
      sSup ((fun g : X × Y → ℝ => (1 / (n : ℝ)) *
        ∑ i, (if σ i then (1 : ℝ) else -1) * g (S i)) '' G')) := by
    intro σ; simp_rw [hradeq σ]; exact (hrad σ).const_mul k
  have hGb' : ∀ g ∈ G', ∀ z, g z ∈ Set.Icc (0 : ℝ) 1 := by
    rintro _ ⟨h, hh, rfl⟩ z
    obtain ⟨h0, h1⟩ := hb h hh z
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
  have hERC : FoundationsML.MultiClass.EmpiricalRademacherComplexity G' S =
      k * FoundationsML.MultiClass.EmpiricalRademacherComplexity (ℓ '' H) S := by
    unfold FoundationsML.MultiClass.EmpiricalRademacherComplexity
    simp_rw [hradeq _ S, Set.image_image]; rw [← mul_sum]; ring
  rw [hERC] at h1
  simp only [sc, integral_const_mul, ← mul_sum] at h1
  have hkB : BΨ * k = 1 := by rw [hk]; field_simp
  have := mul_le_mul_of_nonneg_left h1 hBΨ.le
  have e1 : BΨ * (k * ∫ z, ℓ h z ∂D) = ∫ z, ℓ h z ∂D := by
    rw [← mul_assoc, hkB, one_mul]
  have e2 : BΨ * (1 / (n : ℝ) * (k * ∑ i, ℓ h (S i)) +
      2 * (k * FoundationsML.MultiClass.EmpiricalRademacherComplexity (ℓ '' H) S) +
      3 * Real.sqrt (Real.log (2 / δ) / (2 * n))) =
      1 / (n : ℝ) * ∑ i, ℓ h (S i) +
      2 * FoundationsML.MultiClass.EmpiricalRademacherComplexity (ℓ '' H) S +
      3 * BΨ * Real.sqrt (Real.log (2 / δ) / (2 * n)) := by
    linear_combination (1 / (n : ℝ) * ∑ i, ℓ h (S i) +
      2 * FoundationsML.MultiClass.EmpiricalRademacherComplexity (ℓ '' H) S) * hkB
  rw [e1, e2] at this; linarith

lemma sch_zero {d c : ℕ} (p : ℝ) (hp : 1 ≤ p) :
    (∑ k, ((isHermitian_conjTranspose_mul_self (0 : Matrix (Fin d) (Fin c) ℝ)).eigenvalues k) ^ (p / 2))
      ^ (1 / p) = 0 := by
  set A := isHermitian_conjTranspose_mul_self (0 : Matrix (Fin d) (Fin c) ℝ)
  have hnn : ∀ k, 0 ≤ A.eigenvalues k :=
    (posSemidef_conjTranspose_mul_self (0 : Matrix (Fin d) (Fin c) ℝ)).eigenvalues_nonneg
  have hsum : ∑ k, A.eigenvalues k = 0 := by
    have h := A.trace_eq_sum_eigenvalues
    have h' : ∑ k, A.eigenvalues k = ((0 : Matrix (Fin d) (Fin c) ℝ)ᴴ * (0 : Matrix (Fin d) (Fin c) ℝ)).trace := by
      rw [h]; simp
    rw [h']; simp
  have h0 : ∀ k, A.eigenvalues k = 0 := fun k =>
    (sum_eq_zero_iff_of_nonneg fun k _ => hnn k).1 hsum k (mem_univ k)
  simp only [h0]
  rw [Real.zero_rpow (by linarith), sum_const_zero, Real.zero_rpow (by positivity)]

end C10Aux


open C10Aux

theorem solution {n c d : ℕ} (hn : 1 ≤ n) (hc : 1 ≤ c)
    (D : Measure ((Fin d → ℝ) × Fin c)) [IsProbabilityMeasure D]
    (p Λ : ℝ) (hp : 1 ≤ p) (hΛ : 0 < Λ)
    (Ψ : Fin c → (Fin c → ℝ) → ℝ) (L : ℝ) (hL : 0 < L)
    (hlip : ∀ y u v, |Ψ y u - Ψ y v| ≤ L * univ.sup' ⟨⟨0, hc⟩, mem_univ _⟩ (fun j => |u j - v j|))
    (BΨ : ℝ) (hBΨ : 0 < BΨ) :
    let sch : Matrix (Fin d) (Fin c) ℝ → ℝ := fun W =>
      (∑ k, ((isHermitian_conjTranspose_mul_self W).eigenvalues k) ^ (p / 2)) ^ (1 / p)
    let H : Set ((Fin d → ℝ) → Fin c → ℝ) :=
      {h | ∃ W : Matrix (Fin d) (Fin c) ℝ, sch W ≤ Λ ∧ h = fun x j => ∑ r, W r j * x r}
    let B : (Fin n → (Fin d → ℝ) × Fin c) → ℝ := fun S =>
      univ.sup' ⟨⟨0, hn⟩, mem_univ _⟩ (fun i => Real.sqrt (∑ r, (S i).1 r ^ 2))
    let R : (Fin n → (Fin d → ℝ) × Fin c) → ℝ := fun S =>
      ⨆ V : Fin n × Fin c → Fin n × Fin c,
        (∑ ε : Fin n × Fin c → Bool,
          ⨆ W : {W : Matrix (Fin d) (Fin c) ℝ // sch W ≤ Λ},
            ∑ a, (if ε a then (1 : ℝ) else -1) * ∑ r, W.1 r (V a).2 * (S (V a).1).1 r) /
          2 ^ (n * c) / (n * c)
    (∀ h ∈ H, ∀ z : (Fin d → ℝ) × Fin c, Ψ z.2 (h z.1) ∈ Set.Icc 0 BΨ) →
    (∀ h ∈ H, Measurable (fun z : (Fin d → ℝ) × Fin c => Ψ z.2 (h z.1))) →
    Measurable (fun S : Fin n → (Fin d → ℝ) × Fin c =>
      sSup ((fun h : (Fin d → ℝ) → Fin c → ℝ => (∫ z, Ψ z.2 (h z.1) ∂D) -
        (1 / (n : ℝ)) * ∑ i, Ψ (S i).2 (h (S i).1)) '' H)) →
    Measurable (fun W : (Fin n → (Fin d → ℝ) × Fin c) × (Fin n → (Fin d → ℝ) × Fin c) =>
      sSup ((fun h : (Fin d → ℝ) → Fin c → ℝ => (1 / (n : ℝ)) *
        ∑ i, (Ψ (W.2 i).2 (h (W.2 i).1) - Ψ (W.1 i).2 (h (W.1 i).1))) '' H)) →
    (∀ σ : Fin n → Bool, Measurable (fun S : Fin n → (Fin d → ℝ) × Fin c =>
      sSup ((fun h : (Fin d → ℝ) → Fin c → ℝ => (1 / (n : ℝ)) *
        ∑ i, (if σ i then (1 : ℝ) else -1) * Ψ (S i).2 (h (S i).1)) '' H))) →
    (∀ (S : Fin n → (Fin d → ℝ) × Fin c), ∀ h ∈ H,
      Real.sqrt ((1 / n) * ∑ i, Ψ (S i).2 (h (S i).1) ^ 2) ≤
        2 * Real.exp 1 * (Λ * B S) * n * c * L) →
    (∀ (S : Fin n → (Fin d → ℝ) × Fin c), ∀ ε > 4 * L * R S,
      ∃ C : Finset (Fin n → ℝ), ∀ h ∈ H, ∃ v ∈ C, ∀ i, |Ψ (S i).2 (h (S i).1) - v i| ≤ ε) →
    (∀ (S : Fin n → (Fin d → ℝ) × Fin c), ∀ ε > 4 * L * R S,
      Real.log (sInf {m | ∃ C : Finset (Fin n → ℝ), C.card = m ∧
        ∀ h ∈ H, ∃ v ∈ C, ∀ i, |Ψ (S i).2 (h (S i).1) - v i| ≤ ε} : ℕ) ≤
        16 * n * c * L ^ 2 * R S ^ 2 / ε ^ 2 *
          Real.log (2 * Real.exp 1 * (Λ * B S) * n * c * L / ε)) →
    ∀ δ : ℝ, 0 < δ → δ < 1 →
    1 - δ ≤ (Measure.pi (fun _ : Fin n => D)
      {S : Fin n → (Fin d → ℝ) × Fin c | ∀ h ∈ H, (∫ z, Ψ z.2 (h z.1) ∂D) -
        (1 / (n : ℝ)) * ∑ i, Ψ (S i).2 (h (S i).1) -
        3 * BΨ * Real.sqrt (Real.log (2 / δ) / (2 * n)) ≤
        27 * L * Λ * B S / Real.sqrt n * (if p ≤ 2 then 1 else (min c d : ℝ) ^ (1 / 2 - 1 / p)) *
          (1 + Real.logb 2 (Real.sqrt 2 * (n : ℝ) ^ (3 / 2 : ℝ) * c) ^ (3 / 2 : ℝ))}).toReal := by
  intro sch H B R hb hm hΦ hghost hrad hBpsi hcov hlog δ hδ hδ1
  classical
  set ℓ : ((Fin d → ℝ) → Fin c → ℝ) → (Fin d → ℝ) × Fin c → ℝ :=
    fun h z => Ψ z.2 (h z.1) with hℓ
  have hHne : H.Nonempty := ⟨fun x j => ∑ r, (0 : Matrix (Fin d) (Fin c) ℝ) r j * x r,
    0, by show sch 0 ≤ Λ; rw [show sch 0 = 0 from sch_zero p hp]; exact hΛ.le, rfl⟩
  have h36 := eq36 hn D H ℓ BΨ hBΨ hb hm hΦ hghost hrad δ hδ hδ1
  refine h36.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_))
  intro S hS h hh
  have h1 := hS h hh
  refine h1.trans ?_
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  set κ : ℝ := if p ≤ 2 then 1 else (min c d : ℝ) ^ (1 / 2 - 1 / p) with hκ
  have hκ0 : 0 ≤ κ := by rw [hκ]; split_ifs <;> positivity
  have hB0 : 0 ≤ B S := (Real.sqrt_nonneg _).trans
    (le_sup' (fun i => Real.sqrt (∑ r, (S i).1 r ^ 2)) (mem_univ ⟨0, hn⟩))
  rcases hB0.eq_or_lt with hBz | hBpos
  · have hx0 : ∀ i, (S i).1 = 0 := by
      intro i
      have h0 : Real.sqrt (∑ r, (S i).1 r ^ 2) ≤ 0 :=
        (le_sup' (fun i => Real.sqrt (∑ r, (S i).1 r ^ 2)) (mem_univ i)).trans hBz.symm.le
      have h2 : ∑ r, (S i).1 r ^ 2 = 0 := by
        have := Real.sqrt_eq_zero'.1 (le_antisymm h0 (Real.sqrt_nonneg _))
        exact le_antisymm this (sum_nonneg fun r _ => sq_nonneg _)
      funext r
      have := (sum_eq_zero_iff_of_nonneg fun r _ => sq_nonneg ((S i).1 r)).1 h2 r (mem_univ r)
      simpa using this
    have hE := erc_const (ℓ '' H) (hHne.image _) S (fun i => Ψ (S i).2 0) (by
      rintro _ ⟨h', ⟨W, -, rfl⟩, rfl⟩ i
      simp only [hℓ, hx0 i]
      congr 1; funext j; simp)
    rw [hE, ← hBz]; simp
  have hLD := FoundationsML.MultiClass.schatten_norm_worst_case_rademacher_complexity_bounds hn hc
    (fun i => (S i).1) p Λ hp hΛ.le
  dsimp only at hLD
  obtain ⟨hup, V0, hV0⟩ := hLD
  set U := Λ * B S / Real.sqrt (n * c) * κ with hU
  set Lo := Λ * B S / Real.sqrt (2 * n * c) with hLo
  have hbdd : BddAbove (Set.range fun V : Fin n × Fin c → Fin n × Fin c =>
      (∑ ε : Fin n × Fin c → Bool,
          ⨆ W : {W : Matrix (Fin d) (Fin c) ℝ // sch W ≤ Λ},
            ∑ a, (if ε a then (1 : ℝ) else -1) * ∑ r, W.1 r (V a).2 * (S (V a).1).1 r) /
          2 ^ (n * c) / (n * c)) := (Set.finite_range _).bddAbove
  have : Nonempty (Fin n × Fin c → Fin n × Fin c) := ⟨id⟩
  have hRU : R S ≤ U := ciSup_le hup
  have hLoR : Lo ≤ R S := hV0.trans (le_ciSup hbdd V0)
  have hLo0 : 0 < Lo := by rw [hLo]; positivity
  have hR0 : 0 < R S := hLo0.trans_le hLoR
  have hEB := erc_bound hn hc (ℓ '' H) (hHne.image _) S L (R S) (Λ * B S) U Lo hL hR0
    (by positivity)
    (by rintro _ ⟨h', hh', rfl⟩; exact hBpsi S h' hh')
    (by intro ε hε; obtain ⟨C, hC⟩ := hcov S ε hε
        exact ⟨C, by rintro _ ⟨h', hh', rfl⟩; exact hC h' hh'⟩)
    (by intro ε hε; simp only [Set.forall_mem_image]; exact hlog S ε hε)
    hRU hLoR hLo0
  refine hEB.trans ?_
  have hn32 : (n : ℝ) ^ (3 / 2 : ℝ) = n * Real.sqrt n := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add' hn0.le (by norm_num), Real.rpow_one]
  have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn0
  have hsqc : 0 < Real.sqrt (c : ℝ) := Real.sqrt_pos.2 hc0
  have hs2nc : Real.sqrt (2 * n * c) = Real.sqrt 2 * Real.sqrt n * Real.sqrt c := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
  have hsnc : Real.sqrt (n * c) = Real.sqrt n * Real.sqrt c := Real.sqrt_mul hn0.le _
  have hcc : Real.sqrt (c : ℝ) * Real.sqrt c = c := Real.mul_self_sqrt hc0.le
  have harg : Λ * B S * n * Real.sqrt c / Lo = Real.sqrt 2 * (n : ℝ) ^ (3 / 2 : ℝ) * c := by
    rw [hLo, hs2nc, hn32]
    have hcs : Real.sqrt (c : ℝ) ^ 2 = c := Real.sq_sqrt hc0.le
    field_simp
    rw [hcs]
  have hUeq : 27 * L * Real.sqrt c * U = 27 * L * Λ * B S / Real.sqrt n * κ := by
    rw [hU, hsnc]; field_simp
  rw [harg, hUeq]
