-- Prove2me | solution 1 for DynThreshRD.sparse_density_curvature
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:09:55.872426+00:00
-- url     : https://prove2.me/submissions/494b034b-1719-4b5d-a7d7-229ce457e9a7

import Definitions.hex_e4.hex_98.Def_DynThreshRD_SparseBounds
open DynThreshRD DynThreshRD.SparseDesign MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false

private abbrev I := Icc ((0:ℝ)-1/4) (0+1/4)
private lemma udf {x : ℝ} (hx : x ∈ I) : UniqueDiffWithinAt ℝ I x :=
  uniqueDiffOn_Icc (by norm_num) x hx
private lemma flat_one {x : ℝ} (hx : x ∈ I) : flat x = 1 := by
  have h : x ∈ Ioc (-(1/2):ℝ) (1/2) := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  exact indicator_of_mem h _
private lemma bump_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) bump := by
  unfold bump
  exact (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id |>.sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))
private lemma bump_support : HasCompactSupport bump := by
  apply HasCompactSupport.intro (K := Icc (1/8:ℝ) (1/4)) isCompact_Icc
  intro x hx
  rcases not_and_or.mp hx with h | h
  · simp only [not_le] at h
    unfold bump; rw [Real.smoothTransition.zero_of_nonpos (by linarith),zero_mul]
  · simp only [not_le] at h
    unfold bump; rw [Real.smoothTransition.zero_of_nonpos (x := 2-8*x) (by linarith),mul_zero]
private lemma bump_bdd : ∃ C : ℝ, 1 ≤ C ∧ ∀ x, |deriv (deriv bump) x| ≤ C := by
  have hc : Continuous (deriv^[2] bump) := (bump_cd.iterate_deriv 2).continuous
  obtain ⟨C,hC⟩ := Continuous.bounded_above_of_compact_support hc bump_support.deriv.deriv
  exact ⟨max 1 C,le_max_left _ _,fun x => (hC x).trans (le_max_right _ _)⟩

-- Transport a second-derivative computation across equality on the common window.
private lemma smooth_eq {f g g₁ g₂ : ℝ → ℝ} (h : EqOn f g I)
    (h1 : ∀ x, HasDerivAt g (g₁ x) x) (h2 : ∀ x, HasDerivAt g₁ (g₂ x) x) :
    TwiceDiffOn 0 (1/4) f ∧ ∀ x ∈ I, d2within 0 (1/4) f x = g₂ x := by
  have he : EqOn (derivWithin f I) g₁ I := fun x hx => by
    rw [derivWithin_congr h (h hx)]
    exact (h1 x).hasDerivWithinAt.derivWithin (udf hx)
  exact ⟨⟨DifferentiableOn.congr (fun x _ => (h1 x).differentiableAt.differentiableWithinAt) h,
    DifferentiableOn.congr (fun x _ => (h2 x).differentiableAt.differentiableWithinAt) he⟩,
    fun x hx => (derivWithin_congr he (he hx)).trans ((h2 x).hasDerivWithinAt.derivWithin (udf hx))⟩
private lemma constant_case {f : ℝ → ℝ} (v : ℝ) (hf : EqOn f (fun _ => v) I) :
    TwiceDiffOn 0 (1/4) f ∧ ∀ x ∈ I, d2within 0 (1/4) f x = 0 :=
  smooth_eq hf (fun x => hasDerivAt_const x v) (fun x => hasDerivAt_const x 0)
private lemma bump_case {f : ℝ → ℝ} (a : ℝ) (hf : EqOn f (fun x => bump (x/a)) I) :
    TwiceDiffOn 0 (1/4) f ∧
      ∀ x ∈ I, d2within 0 (1/4) f x = a⁻¹*(a⁻¹*deriv (deriv bump) (x/a)) := by
  have h1 : Differentiable ℝ bump := bump_cd.differentiable (by simp)
  have h2 : Differentiable ℝ (deriv bump) := (bump_cd.iterate_deriv 1).differentiable (by simp)
  apply smooth_eq hf (g₁ := fun x => a⁻¹ * deriv bump (x/a))
  · intro x
    convert (h1 (x/a)).hasDerivAt.comp x ((hasDerivAt_id x).div_const a) using 1 <;> first | rfl | simp [mul_comm]
  · intro x
    convert (((h2 (x/a)).hasDerivAt.comp x ((hasDerivAt_id x).div_const a)).const_mul a⁻¹) using 1 <;> first | rfl | simp [mul_comm]

open Classical in
private lemma ds (t : ℕ) (s : PHist (t+1)) (z : ℝ) :
    density (t+1) s z = (if t+1 = slot ⌊first s⌋₊ then flat z *
      (if active (⌊first s⌋₊/2) ∧ ⌊first s⌋₊%2=1 then bump (z / width (⌊first s⌋₊/2)) else 1) else 0) := rfl
private lemma env1 (t) (s : PHist t) : 1 ≤ envelope t s := by
  unfold envelope
  split_ifs; linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 4) t]; simp

theorem solution : ∃ C : ℝ, 1 ≤ C ∧ ∀ (t : ℕ) (s : PHist t),
    TwiceDiffOn 0 (1/4) (density t s) ∧
    (∀ x ∈ Icc ((0:ℝ)-1/4) (0+1/4), |d2within 0 (1/4) (density t s) x| ≤ C * envelope t s ∧ density t s x ≤ 1) ∧
    ((∃ v : ℝ, EqOn (density t s) (fun _ => v) (Icc ((0:ℝ)-1/4) (0+1/4))) ∨
      (0 < t ∧ resultY t (label t s) = 0)) := by
  classical
  obtain ⟨C,hC,hB⟩ := bump_bdd
  refine ⟨C,hC,fun t s => ?_⟩
  have hCe : 0 ≤ C * envelope t s := mul_nonneg (zero_le_one.trans hC) (zero_le_one.trans (env1 t s))
  have hcst (v : ℝ) (hv : v ≤ 1) (hf : EqOn (density t s) (fun _ => v) I) :
      TwiceDiffOn 0 (1/4) (density t s) ∧
      (∀ x ∈ I, |d2within 0 (1/4) (density t s) x| ≤ C * envelope t s ∧ density t s x ≤ 1) ∧
      ((∃ v : ℝ, EqOn (density t s) (fun _ => v) I) ∨ (0<t ∧ resultY t (label t s)=0)) := by
    obtain ⟨ht,he⟩ := constant_case v hf
    exact ⟨ht,fun x hx => ⟨by rw [he x hx,abs_zero]; exact hCe,(hf hx).le.trans hv⟩,Or.inl ⟨v,hf⟩⟩
  cases t with
  | zero => exact hcst 0 zero_le_one fun _ _ => rfl
  | succ t =>
    let j := ⌊first s⌋₊
    by_cases hv : t+1=slot j
    · by_cases hb : active (j/2) ∧ j%2=1
      · have hslot : t+1=j/2 := hv.trans (if_pos hb.1)
        have hf : EqOn (density (t+1) s) (fun x => bump (x/width (j/2))) I := by
          intro x hx; rw [ds,if_pos hv,if_pos hb,flat_one hx,one_mul]
        obtain ⟨ht,he⟩ := bump_case _ hf
        refine ⟨ht,fun x hx => ⟨?_,(hf hx).le.trans (bump_le_one _)⟩,Or.inr ⟨by omega,?_⟩⟩
        · rw [he x hx,abs_mul,abs_mul,← mul_assoc,abs_inv,abs_of_nonneg (by unfold width; positivity)]
          have hw : (width (j/2))⁻¹ * (width (j/2))⁻¹ = (4:ℝ)^(t+1) := by
            rw [← hslot]; simp [width,←mul_pow] <;> norm_num
          rw [hw]
          have henv : envelope (t+1) s = 1+4^(t+1) := by
            unfold envelope; rw [if_pos]; change 2*(t+1) ≤ j; omega
          rw [henv]
          nlinarith [mul_le_mul_of_nonneg_left (hB (x/width (j/2))) (pow_nonneg (by norm_num : (0:ℝ) ≤ 4) (t+1))]
        · change resultY (t+1) j = 0
          have hsig : signal j = 0 := if_neg (by omega : ¬ (active (j/2) ∧ j%2=0))
          simp [resultY,hsig]
      · exact hcst 1 le_rfl fun x hx => by rw [ds,if_pos hv,if_neg hb,flat_one hx,mul_one]
    · exact hcst 0 zero_le_one fun x _ => by rw [ds,if_neg hv]
