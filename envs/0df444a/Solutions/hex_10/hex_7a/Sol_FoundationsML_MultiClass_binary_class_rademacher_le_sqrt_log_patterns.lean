-- Prove2me | solution 1 for FoundationsML.MultiClass.binary_class_rademacher_le_sqrt_log_patterns
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:45:04.083312+00:00
-- url     : https://prove2.me/submissions/4f4c3c43-c336-45b7-918d-ae1158f52373

import Mathlib
import Definitions.hex_8e.hex_2d.Def_FoundationsML_MultiClass_EmpiricalRademacherComplexity_v2

open FoundationsML.MultiClass

open Finset in
theorem solution {Z : Type*} {m : ℕ} (hm : 0 < m) (H : Set (Z → ℝ)) (hH : H.Nonempty)
    (S : Fin m → Z) (P : Finset (Fin m → ℝ)) (hP : ∀ h ∈ H, (fun i => h (S i)) ∈ P)
    (hPpm : ∀ v ∈ P, ∀ i, v i = 1 ∨ v i = -1) :
    EmpiricalRademacherComplexity H S ≤ Real.sqrt (2 * Real.log P.card / m) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨h0, hh0⟩ := hH
  have hPne : P.Nonempty := ⟨_, hP h0 hh0⟩
  set s : Bool → ℝ := fun b => if b then (1 : ℝ) else -1 with hs
  set Zσ : (Fin m → Bool) → ℝ := fun σ => P.sup' hPne (fun v => ∑ i, s (σ i) * v i) with hZσ
  set E : ℝ := (1 / (2 : ℝ) ^ m) * ∑ σ : Fin m → Bool, Zσ σ with hE
  -- step 1: reduce to the finite pattern set
  have hstep1 : EmpiricalRademacherComplexity H S ≤ (1 / m) * E := by
    have hterm : ∀ σ : Fin m → Bool, sSup ((fun g : Z → ℝ =>
        (1 / (m : ℝ)) * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * g (S i)) '' H) ≤
        (1 / m) * Zσ σ := by
      intro σ
      apply csSup_le (Set.Nonempty.image _ ⟨h0, hh0⟩)
      rintro _ ⟨g, hg, rfl⟩
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact le_sup' (fun v => ∑ i, s (σ i) * v i) (hP g hg)
    unfold EmpiricalRademacherComplexity
    calc (1 / (2 : ℝ) ^ m) * ∑ σ : Fin m → Bool, sSup ((fun g : Z → ℝ =>
          (1 / (m : ℝ)) * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * g (S i)) '' H)
        ≤ (1 / (2 : ℝ) ^ m) * ∑ σ : Fin m → Bool, (1 / m) * Zσ σ :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun σ _ => hterm σ) (by positivity)
      _ = (1 / m) * E := by rw [hE, ← mul_sum]; ring
  -- step 2: the exponential-moment bound E ≤ log N / λ + λ m / 2 for all λ > 0
  have hcard2 : ((Fintype.card (Fin m → Bool) : ℕ) : ℝ) = (2 : ℝ) ^ m := by
    simp [Fintype.card_fun, Fintype.card_bool]
  have hmgf : ∀ v ∈ P, ∀ t : ℝ, (1 / (2 : ℝ) ^ m) * ∑ σ : Fin m → Bool,
      Real.exp (t * ∑ i, s (σ i) * v i) ≤ Real.exp (t ^ 2 * m / 2) := by
    intro v hv t
    have hprod : ∀ σ : Fin m → Bool, Real.exp (t * ∑ i, s (σ i) * v i) =
        ∏ i, Real.exp (t * (s (σ i) * v i)) := by
      intro σ; rw [mul_sum, Real.exp_sum]
    simp_rw [hprod]
    rw [← Fintype.prod_sum (fun i b => Real.exp (t * (s b * v i)))]
    have hfac : ∀ i, ∑ b : Bool, Real.exp (t * (s b * v i)) = 2 * Real.cosh (t * v i) := by
      intro i
      rw [Fintype.sum_bool, Real.cosh_eq]; simp only [hs, if_true, Bool.false_eq_true, if_false]
      ring_nf
    simp_rw [hfac]
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← mul_assoc,
      one_div, inv_mul_cancel₀ (by positivity), one_mul]
    calc ∏ i, Real.cosh (t * v i) ≤ ∏ i, Real.exp ((t * v i) ^ 2 / 2) :=
          prod_le_prod (fun i _ => (Real.cosh_pos _).le) (fun i _ => Real.cosh_le_exp_half_sq _)
      _ = Real.exp (t ^ 2 * m / 2) := by
          rw [← Real.exp_sum]; congr 1
          have : ∀ i, (t * v i) ^ 2 / 2 = t ^ 2 / 2 := by
            intro i; rcases hPpm v hv i with h1 | h1 <;> rw [h1] <;> ring
          simp_rw [this]; rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hcore : ∀ t : ℝ, 0 < t → t * E ≤ Real.log P.card + t ^ 2 * m / 2 := by
    intro t ht
    have hjensen : Real.exp (t * E) ≤ (1 / (2 : ℝ) ^ m) * ∑ σ : Fin m → Bool, Real.exp (t * Zσ σ) := by
      have hc := (convexOn_exp).map_sum_le (t := (univ : Finset (Fin m → Bool)))
        (w := fun _ => 1 / (2 : ℝ) ^ m) (p := fun σ => t * Zσ σ)
        (fun _ _ => by positivity)
        (by rw [sum_const, card_univ, nsmul_eq_mul, hcard2]; field_simp)
        (fun _ _ => Set.mem_univ _)
      simp only [smul_eq_mul] at hc
      calc Real.exp (t * E)
          = Real.exp (∑ σ : Fin m → Bool, 1 / (2 : ℝ) ^ m * (t * Zσ σ)) := by
            congr 1; rw [hE, mul_sum, mul_sum]; apply sum_congr rfl; intro σ _; ring
        _ ≤ ∑ σ : Fin m → Bool, 1 / (2 : ℝ) ^ m * Real.exp (t * Zσ σ) := hc
        _ = _ := by rw [mul_sum]
    have hmax : ∀ σ, Real.exp (t * Zσ σ) ≤ ∑ v ∈ P, Real.exp (t * ∑ i, s (σ i) * v i) := by
      intro σ
      obtain ⟨v0, hv0, he⟩ := exists_mem_eq_sup' hPne (fun v => ∑ i, s (σ i) * v i)
      simp only [hZσ]; rw [he]
      exact single_le_sum (f := fun v => Real.exp (t * ∑ i, s (σ i) * v i))
        (fun v _ => (Real.exp_pos _).le) hv0
    have hsum : (1 / (2 : ℝ) ^ m) * ∑ σ : Fin m → Bool, Real.exp (t * Zσ σ) ≤
        P.card * Real.exp (t ^ 2 * m / 2) := by
      calc (1 / (2 : ℝ) ^ m) * ∑ σ : Fin m → Bool, Real.exp (t * Zσ σ)
          ≤ (1 / (2 : ℝ) ^ m) * ∑ σ : Fin m → Bool, ∑ v ∈ P, Real.exp (t * ∑ i, s (σ i) * v i) :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun σ _ => hmax σ) (by positivity)
        _ = ∑ v ∈ P, (1 / (2 : ℝ) ^ m) * ∑ σ : Fin m → Bool, Real.exp (t * ∑ i, s (σ i) * v i) := by
            rw [sum_comm, mul_sum]
        _ ≤ ∑ _v ∈ P, Real.exp (t ^ 2 * m / 2) := sum_le_sum fun v hv => hmgf v hv t
        _ = P.card * Real.exp (t ^ 2 * m / 2) := by rw [sum_const, nsmul_eq_mul]
    have hNpos : (0 : ℝ) < P.card := by exact_mod_cast hPne.card_pos
    have := hjensen.trans hsum
    have hlog := Real.log_le_log (Real.exp_pos _) this
    rw [Real.log_exp, Real.log_mul hNpos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    exact hlog
  -- step 3: optimize over λ
  have hL0 : 0 ≤ Real.log P.card := Real.log_nonneg (by exact_mod_cast hPne.card_pos)
  have hfinal : E ≤ Real.sqrt (2 * Real.log P.card * m) := by
    rcases hL0.eq_or_lt with hL | hL
    · -- log N = 0: E ≤ λ m / 2 for all λ > 0
      rw [← hL, mul_zero, zero_mul, Real.sqrt_zero]
      by_contra hpos; push Not at hpos
      have := hcore (E / m) (by positivity)
      rw [← hL] at this
      have : E / m * E ≤ (E / m) ^ 2 * m / 2 := by linarith
      have h2 : (E / m) ^ 2 * m / 2 = E / m * E / 2 := by field_simp
      rw [h2] at this
      have : 0 < E / m * E := by positivity
      linarith
    · set t : ℝ := Real.sqrt (2 * Real.log P.card / m) with ht
      have ht0 : 0 < t := Real.sqrt_pos.2 (by positivity)
      have hc := hcore t ht0
      have ht2 : t ^ 2 = 2 * Real.log P.card / m := Real.sq_sqrt (by positivity)
      have hEt : t * E ≤ 2 * Real.log P.card := by
        rw [ht2] at hc; have : 2 * Real.log ↑P.card / ↑m * ↑m / 2 = Real.log P.card := by
          field_simp
        linarith
      have hprod : t * Real.sqrt (2 * Real.log P.card * m) = 2 * Real.log P.card := by
        rw [ht, ← Real.sqrt_mul (by positivity)]
        rw [show 2 * Real.log ↑P.card / ↑m * (2 * Real.log ↑P.card * ↑m) = (2 * Real.log P.card) ^ 2 by
          field_simp]
        exact Real.sqrt_sq (by positivity)
      by_contra hlt; push Not at hlt
      have := mul_lt_mul_of_pos_left hlt ht0
      linarith
  calc EmpiricalRademacherComplexity H S ≤ (1 / m) * E := hstep1
    _ ≤ (1 / m) * Real.sqrt (2 * Real.log P.card * m) :=
        mul_le_mul_of_nonneg_left hfinal (by positivity)
    _ = Real.sqrt (2 * Real.log P.card / m) := by
        rw [show 2 * Real.log ↑P.card / ↑m = (2 * Real.log ↑P.card * ↑m) / (m : ℝ) ^ 2 by
          field_simp, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hmR.le]
        ring
