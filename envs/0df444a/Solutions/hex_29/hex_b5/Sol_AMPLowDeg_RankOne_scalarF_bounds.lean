-- Prove2me | solution 1 for AMPLowDeg.RankOne.scalarF_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:46:38.776964+00:00
-- url     : https://prove2.me/submissions/a997e908-206b-4464-bed4-12db44d3b002

import Mathlib
import Definitions.hex_40.hex_4c.Def_AMPLowDeg_RankOne_Lib
import Theorems.hex_03.hex_cd.Thm_AMPLowDeg_RankOne_bayes_chan
import Theorems.hex_20.hex_7c.Thm_AMPLowDeg_RankOne_post_regular

open MeasureTheory ProbabilityTheory
open Classical

namespace AMPLD_FS2
open AMPLowDeg.RankOne

lemma one_add_pow_le (m : ℕ) (x : ℝ) (hx : 0 ≤ x) : (1 + x) ^ m ≤ 2 ^ m * (1 + x ^ m) := by
  rcases le_total x 1 with h | h
  · calc (1 + x) ^ m ≤ 2 ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
      _ ≤ 2 ^ m * (1 + x ^ m) := by
        have : 0 ≤ x ^ m := pow_nonneg hx m
        nlinarith [pow_pos (show (0:ℝ) < 2 by norm_num) m]
  · calc (1 + x) ^ m ≤ (2 * x) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
      _ = 2 ^ m * x ^ m := mul_pow _ _ _
      _ ≤ 2 ^ m * (1 + x ^ m) := by
        have := pow_pos (show (0:ℝ) < 2 by norm_num) m
        nlinarith

lemma gauss_abs_pow (m : ℕ) : Integrable (fun z : ℝ => |z| ^ m) (gaussianReal 0 1) := by
  have h : MemLp (id : ℝ → ℝ) ((m : NNReal) : ENNReal) (gaussianReal 0 1) := memLp_id_gaussianReal _
  have h' : MemLp (id : ℝ → ℝ) (m : ENNReal) (gaussianReal 0 1) := by simpa using h
  simpa [Real.norm_eq_abs] using h'.integrable_norm_pow'

lemma int_one_add_pow (ν : Measure ℝ) [IsProbabilityMeasure ν] (m : ℕ)
    (h : Integrable (fun x : ℝ => |x| ^ m) ν) : Integrable (fun x : ℝ => (1 + |x|) ^ m) ν := by
  refine Integrable.mono' (((integrable_const (1:ℝ)).add h).const_mul (2 ^ m))
    (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact one_add_pow_le m |x| (abs_nonneg x)

noncomputable def P (m : ℕ) (p : ℝ × ℝ) : ℝ := ((1 + |p.1|) * (1 + |p.2|)) ^ m

lemma P_one_le (m : ℕ) (p : ℝ × ℝ) : 1 ≤ P m p := by
  unfold P; apply one_le_pow₀
  nlinarith [abs_nonneg p.1, abs_nonneg p.2, mul_nonneg (abs_nonneg p.1) (abs_nonneg p.2)]

lemma P_add (m n : ℕ) (p : ℝ × ℝ) : P (m + n) p = P m p * P n p := by unfold P; rw [pow_add]

lemma intP (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π) (m : ℕ) :
    Integrable (P m) (π.prod (gaussianReal 0 1)) := by
  have := (int_one_add_pow π m (hmom m)).mul_prod (int_one_add_pow _ m (gauss_abs_pow m))
  refine this.congr (ae_of_all _ fun p => ?_)
  simp [P, mul_pow]

lemma int_of_le_P (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π) {f : ℝ × ℝ → ℝ}
    (hf : AEStronglyMeasurable f (π.prod (gaussianReal 0 1))) (C : ℝ) (m : ℕ)
    (hb : ∀ p, |f p| ≤ C * P m p) : Integrable f (π.prod (gaussianReal 0 1)) :=
  Integrable.mono' ((intP π hmom m).const_mul C) hf (ae_of_all _ fun p => by
    rw [Real.norm_eq_abs]; exact hb p)

lemma lin_le (a b x y : ℝ) :
    1 + |a * x + b * y| ≤ (1 + |a|) * (1 + |b|) * ((1 + |x|) * (1 + |y|)) := by
  have h1 : |a * x + b * y| ≤ |a| * |x| + |b| * |y| := by
    rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
  have ha := abs_nonneg a; have hb := abs_nonneg b
  have hx := abs_nonneg x; have hy := abs_nonneg y
  have e : (1 + |a|) * (1 + |b|) * ((1 + |x|) * (1 + |y|)) =
      ((1 + |a|) * (1 + |x|)) * ((1 + |b|) * (1 + |y|)) := by ring
  have h2 : 1 + |a| * |x| ≤ (1 + |a|) * (1 + |x|) := by nlinarith
  have h3 : 1 + |b| * |y| ≤ (1 + |b|) * (1 + |y|) := by nlinarith
  have h4 : 0 ≤ |a| * |x| := mul_nonneg ha hx
  have h5 : 0 ≤ |b| * |y| := mul_nonneg hb hy
  rw [e]; nlinarith [mul_le_mul h2 h3 (by linarith) (by positivity)]

lemma lin_pow_le (a b x y : ℝ) (m : ℕ) :
    (1 + |a * x + b * y|) ^ m ≤ ((1 + |a|) * (1 + |b|)) ^ m * P m (x, y) := by
  unfold P; rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by simpa [mul_assoc] using lin_le a b x y) m

/-- transfer from the `n = 1` channel law to `π ⊗ 𝒩(0,1)` -/
lemma transfer (π : Measure ℝ) [IsProbabilityMeasure π] (f : ℝ × ℝ → ℝ) :
    ∫ w, f (w.1 0, w.2 0) ∂(chanLaw π 1) = ∫ p, f p ∂(π.prod (gaussianReal 0 1)) := by
  have hmp : MeasurePreserving (MeasurableEquiv.prodCongr (MeasurableEquiv.funUnique (Fin 1) ℝ)
      (MeasurableEquiv.funUnique (Fin 1) ℝ)) (chanLaw π 1) (π.prod (gaussianReal 0 1)) :=
    (measurePreserving_funUnique π (Fin 1)).prod (measurePreserving_funUnique _ (Fin 1))
  exact hmp.integral_comp' f

end AMPLD_FS2

open AMPLowDeg.RankOne AMPLD_FS2

theorem solution (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π)
    (s : ℝ) (hs : 0 ≤ s) : mean π ^ 2 ≤ scalarF π s ∧ scalarF π s ≤ m2 π := by
  set ν := π.prod (gaussianReal 0 1) with hν
  have hfst : ∀ f : ℝ → ℝ, ∫ p, f p.1 ∂ν = ∫ x, f x ∂π := by
    intro f; rw [hν, integral_fun_fst]; simp
  have hm2 : ∫ p, p.1 ^ 2 ∂ν = m2 π := hfst (fun x => x ^ 2)
  have hmean : ∫ p, p.1 ∂ν = mean π := hfst (fun x => x)
  rcases eq_or_lt_of_le hs with h0 | hpos
  · subst h0
    have hF : scalarF π 0 = mean π ^ 2 := by simp [scalarF]
    rw [hF]
    refine ⟨le_rfl, ?_⟩
    -- Jensen: (∫ x)² ≤ ∫ x²
    have hi1 : Integrable (fun p : ℝ × ℝ => p.1) ν :=
      int_of_le_P π hmom (by fun_prop) 1 1 (fun p => by
        rw [one_mul]; unfold P; simp only [pow_one]
        nlinarith [abs_nonneg p.1, abs_nonneg p.2, mul_nonneg (abs_nonneg p.1) (abs_nonneg p.2)])
    have hi2 : Integrable (fun p : ℝ × ℝ => p.1 ^ 2) ν :=
      int_of_le_P π hmom (by fun_prop) 1 2 (fun p => by
        rw [one_mul]; unfold P; rw [abs_pow, mul_pow]
        have h1 : |p.1| ^ 2 ≤ (1 + |p.1|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
        have h2 : 1 ≤ (1 + |p.2|) ^ 2 := one_le_pow₀ (by linarith [abs_nonneg p.2])
        nlinarith [pow_nonneg (abs_nonneg p.1) 2])
    have hvar : ∫ p, (p.1 - mean π) ^ 2 ∂ν = m2 π - mean π ^ 2 := by
      have e : ∀ p : ℝ × ℝ, (p.1 - mean π) ^ 2 = (p.1 ^ 2 - (2 * mean π) * p.1) + mean π ^ 2 := by
        intro p; ring
      simp_rw [e]
      have hI : Integrable (fun p : ℝ × ℝ => p.1 ^ 2 - 2 * mean π * p.1) ν := hi2.sub (hi1.const_mul _)
      have hJ : Integrable (fun p : ℝ × ℝ => 2 * mean π * p.1) ν := hi1.const_mul _
      rw [integral_add hI (integrable_const _), integral_sub hi2 hJ, integral_const_mul,
        integral_const, hm2, hmean]
      simp [hν]; ring
    have := integral_nonneg (μ := ν) (f := fun p : ℝ × ℝ => (p.1 - mean π) ^ 2)
      (fun p => sq_nonneg _)
    linarith
  · -- s > 0
    obtain ⟨_, _, _, hps, heta, hprod⟩ := post_regular π s hpos
    set η := eta π s with hηdef
    have hpoly : PolySmooth η := by rw [heta]; exact hps 1
    have hηc : Continuous η := hpoly.1.continuous
    obtain ⟨C, L, hCL⟩ := hpoly.2 0
    simp only [iteratedDeriv_zero] at hCL
    have hC : 0 ≤ C := by
      have := hCL 0; simp at this; linarith [abs_nonneg (η 0)]
    have hinner : ∀ h : Fin 1 → ℝ,
        ∫ θ, θ 0 ∂(Measure.pi fun i => post π s (h i)) = η (h 0) := by
      intro h
      have := hprod 1 (fun _ => 1) h
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, pow_one] at this
      rw [this, heta]
    have hgb : ∃ C : ℝ, ∃ L : ℕ, ∀ θ : Fin 1 → ℝ, |θ 0| ≤ C * (1 + ‖θ‖) ^ L :=
      ⟨1, 1, fun θ => by
        have := norm_le_pi_norm θ 0; rw [Real.norm_eq_abs] at this; linarith⟩
    have hΦb : ∃ C : ℝ, ∃ L : ℕ, ∀ h : Fin 1 → ℝ, |η (h 0)| ≤ C * (1 + ‖h‖) ^ L :=
      ⟨C, L, fun h => by
        have h1 := norm_le_pi_norm h 0; rw [Real.norm_eq_abs] at h1
        refine (hCL _).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by linarith) L) hC)⟩
    have hB1 := bayes_chan π hmom 1 s hpos (fun θ => θ 0) (fun _ => 1) (measurable_pi_apply 0)
      measurable_const hgb ⟨1, 0, fun h => by simp⟩
    have hB2 := bayes_chan π hmom 1 s hpos (fun θ => θ 0) (fun h => η (h 0)) (measurable_pi_apply 0)
      (hηc.measurable.comp (measurable_pi_apply 0)) hgb hΦb
    simp only [mul_one, hinner] at hB1 hB2
    have t1 := transfer π (fun p => p.1)
    have t2 := transfer π (fun p => η (s * p.1 + Real.sqrt s * p.2))
    have t3 := transfer π (fun p => p.1 * η (s * p.1 + Real.sqrt s * p.2))
    have t4 := transfer π (fun p => η (s * p.1 + Real.sqrt s * p.2) * η (s * p.1 + Real.sqrt s * p.2))
    have hA : ∫ p, η (s * p.1 + Real.sqrt s * p.2) ∂ν = mean π := by
      rw [← hmean, ← t1, ← t2]; exact hB1.symm
    have hBB : ∫ p, p.1 * η (s * p.1 + Real.sqrt s * p.2) ∂ν =
        ∫ p, η (s * p.1 + Real.sqrt s * p.2) ^ 2 ∂ν := by
      simp_rw [sq]; rw [← t3, ← t4]; exact hB2
    have hF : scalarF π s = ∫ p, η (s * p.1 + Real.sqrt s * p.2) ^ 2 ∂ν := by
      simp [scalarF, hpos.ne', hηdef, hν]
    -- integrability
    set K := ((1 + |s|) * (1 + |Real.sqrt s|)) ^ L with hK
    have hK0 : 0 ≤ K := by positivity
    have hηb : ∀ p : ℝ × ℝ, |η (s * p.1 + Real.sqrt s * p.2)| ≤ (C * K) * P L p := by
      intro p
      refine (hCL _).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by simpa using lin_pow_le s (Real.sqrt s) p.1 p.2 L) hC
    have hmeasη : Measurable (fun p : ℝ × ℝ => η (s * p.1 + Real.sqrt s * p.2)) :=
      hηc.measurable.comp (by fun_prop)
    have hP1 : ∀ p : ℝ × ℝ, |p.1| ≤ P 1 p := fun p => by
      unfold P; simp only [pow_one]
      nlinarith [abs_nonneg p.1, abs_nonneg p.2, mul_nonneg (abs_nonneg p.1) (abs_nonneg p.2)]
    have hi1 : Integrable (fun p : ℝ × ℝ => p.1) ν :=
      int_of_le_P π hmom (by fun_prop) 1 1 (fun p => by rw [one_mul]; exact hP1 p)
    have hi2 : Integrable (fun p : ℝ × ℝ => p.1 ^ 2) ν :=
      int_of_le_P π hmom (by fun_prop) 1 2 (fun p => by
        rw [one_mul, show (2:ℕ) = 1 + 1 from rfl, P_add, abs_pow, sq]
        exact mul_le_mul (hP1 p) (hP1 p) (abs_nonneg _) (by linarith [P_one_le 1 p]))
    have hiη : Integrable (fun p : ℝ × ℝ => η (s * p.1 + Real.sqrt s * p.2)) ν :=
      int_of_le_P π hmom hmeasη.aestronglyMeasurable _ L hηb
    have hiη2 : Integrable (fun p : ℝ × ℝ => η (s * p.1 + Real.sqrt s * p.2) ^ 2) ν :=
      int_of_le_P π hmom (hmeasη.pow_const 2).aestronglyMeasurable ((C * K) * (C * K)) (L + L)
        (fun p => by
          rw [P_add, abs_pow, sq]
          have := hηb p
          have h0 : 0 ≤ C * K * P L p := (abs_nonneg _).trans this
          calc |η _| * |η _| ≤ (C * K * P L p) * (C * K * P L p) :=
                mul_le_mul this this (abs_nonneg _) h0
            _ = _ := by ring)
    have hiθη : Integrable (fun p : ℝ × ℝ => p.1 * η (s * p.1 + Real.sqrt s * p.2)) ν :=
      int_of_le_P π hmom (measurable_fst.mul hmeasη).aestronglyMeasurable (C * K) (1 + L)
        (fun p => by
          rw [P_add, abs_mul]
          have := hηb p
          have h0 : 0 ≤ C * K * P L p := (abs_nonneg _).trans this
          calc |p.1| * |η _| ≤ P 1 p * (C * K * P L p) :=
                mul_le_mul (hP1 p) this (abs_nonneg _) (by linarith [P_one_le 1 p])
            _ = _ := by ring)
    rw [hF]
    set F := ∫ p, η (s * p.1 + Real.sqrt s * p.2) ^ 2 ∂ν with hFdef
    constructor
    · have hvar : ∫ p, (η (s * p.1 + Real.sqrt s * p.2) - mean π) ^ 2 ∂ν = F - mean π ^ 2 := by
        have e : ∀ p : ℝ × ℝ, (η (s * p.1 + Real.sqrt s * p.2) - mean π) ^ 2 =
            (η (s * p.1 + Real.sqrt s * p.2) ^ 2 - (2 * mean π) * η (s * p.1 + Real.sqrt s * p.2))
              + mean π ^ 2 := by intro p; ring
        simp_rw [e]
        have hI : Integrable (fun p : ℝ × ℝ => η (s * p.1 + Real.sqrt s * p.2) ^ 2 -
            2 * mean π * η (s * p.1 + Real.sqrt s * p.2)) ν := hiη2.sub (hiη.const_mul _)
        have hJ : Integrable (fun p : ℝ × ℝ => 2 * mean π * η (s * p.1 + Real.sqrt s * p.2)) ν :=
          hiη.const_mul _
        rw [integral_add hI (integrable_const _), integral_sub hiη2 hJ, integral_const_mul,
          integral_const, hA]
        simp [hν]; ring
      have := integral_nonneg (μ := ν)
        (f := fun p : ℝ × ℝ => (η (s * p.1 + Real.sqrt s * p.2) - mean π) ^ 2) (fun p => sq_nonneg _)
      linarith
    · have hvar : ∫ p, (p.1 - η (s * p.1 + Real.sqrt s * p.2)) ^ 2 ∂ν = m2 π - F := by
        have e : ∀ p : ℝ × ℝ, (p.1 - η (s * p.1 + Real.sqrt s * p.2)) ^ 2 =
            (p.1 ^ 2 - 2 * (p.1 * η (s * p.1 + Real.sqrt s * p.2)))
              + η (s * p.1 + Real.sqrt s * p.2) ^ 2 := by intro p; ring
        simp_rw [e]
        have hI : Integrable (fun p : ℝ × ℝ => p.1 ^ 2 -
            2 * (p.1 * η (s * p.1 + Real.sqrt s * p.2))) ν := hi2.sub (hiθη.const_mul _)
        have hJ : Integrable (fun p : ℝ × ℝ => 2 * (p.1 * η (s * p.1 + Real.sqrt s * p.2))) ν :=
          hiθη.const_mul _
        rw [integral_add hI hiη2, integral_sub hi2 hJ, integral_const_mul, hm2, hBB]
        ring
      have := integral_nonneg (μ := ν)
        (f := fun p : ℝ × ℝ => (p.1 - η (s * p.1 + Real.sqrt s * p.2)) ^ 2) (fun p => sq_nonneg _)
      linarith
