-- Prove2me | solution 1 for TFIMPhaseDiagram.Classical.Supplement.cramer_ldp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T08:53:24.94013+00:00
-- url     : https://prove2.me/submissions/3e0195f1-1ec6-4f71-8d0e-fd0451b4678b

import Definitions.hex_0e.hex_33.Def_TFIMPhaseDiagram_Classical_Supplement_deviations

set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped BigOperators ENNReal symmDiff
noncomputable section

namespace TFIMPhaseDiagram.Classical.Supplement.P26A
open TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.Supplement

lemma mem_jumpUpper (τ : PathData) (A : Finset ℕ) (t : ℝ) :
    t ∈ jumpUpper τ A ↔ ∀ k ∈ A, τ.2.2 k ≤ t := by
  simp [jumpUpper]

lemma pv_expand (τ : PathData) (t : ℝ) :
    pathValue τ t = ∑ A ∈ (Finset.range τ.1).powerset,
      (spin τ.2.1 * (-2 : ℝ) ^ A.card) * (jumpUpper τ A).indicator (fun _ => (1:ℝ)) t := by
  unfold pathValue
  set s := Finset.range τ.1
  have h1 : (-1 : ℝ) ^ (s.filter (fun k => τ.2.2 k ≤ t)).card =
      ∏ k ∈ s, ((-2) * (if τ.2.2 k ≤ t then (1:ℝ) else 0) + 1) := by
    have : ∀ k, ((-2) * (if τ.2.2 k ≤ t then (1:ℝ) else 0) + 1) = if τ.2.2 k ≤ t then -1 else 1 := by
      intro k; split_ifs <;> norm_num
    simp only [this]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rw [h1, Finset.prod_add, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro A hA
  rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const]
  have h2 : ∏ k ∈ A, (if τ.2.2 k ≤ t then (1:ℝ) else 0) =
      (jumpUpper τ A).indicator (fun _ => (1:ℝ)) t := by
    by_cases hall : ∀ k ∈ A, τ.2.2 k ≤ t
    · rw [Finset.prod_eq_one (fun k hk => if_pos (hall k hk)),
        Set.indicator_of_mem ((mem_jumpUpper τ A t).2 hall)]
    · push Not at hall
      obtain ⟨k, hk, hkt⟩ := hall
      rw [Finset.prod_eq_zero hk (if_neg (not_le.2 hkt)),
        Set.indicator_of_notMem (fun h => absurd ((mem_jumpUpper τ A t).1 h k hk) (not_le.2 hkt))]
  rw [h2]; ring


lemma jumpUpper_meas (τ : PathData) (A : Finset ℕ) : MeasurableSet (jumpUpper τ A) :=
  Finset.measurableSet_biInter A (fun _ _ => measurableSet_Ici)

lemma inner_const_ind (r : ℝ) (S : Set ℝ) (hs : MeasurableSet S) (hμs : circleVolume S ≠ ∞) :
    inner ℝ (constL2 r) (indicatorConstLp 2 hs hμs (1 : ℝ)) = r * circleVolume.real S := by
  rw [real_inner_comm, L2.inner_indicatorConstLp_one]
  have hc : (constL2 r : ℝ → ℝ) =ᵐ[circleVolume] fun _ => r := MemLp.coeFn_toLp _
  rw [setIntegral_congr_ae hs (hc.mono (fun x hx _ => hx))]
  rw [setIntegral_const, smul_eq_mul, mul_comm]

lemma inner_path (r : ℝ) (τ : PathData) :
    inner ℝ (constL2 r) (pathL2 τ) = r * ∫ t, pathValue τ t ∂circleVolume := by
  unfold pathL2
  rw [inner_sum]
  simp only [inner_smul_right]
  have hint : ∀ A : Finset ℕ, Integrable ((jumpUpper τ A).indicator (fun _ => (1:ℝ))) circleVolume :=
    fun A => (integrable_const (1:ℝ)).indicator (jumpUpper_meas τ A)
  rw [show (fun t => pathValue τ t) = fun t => ∑ A ∈ (Finset.range τ.1).powerset,
      (spin τ.2.1 * (-2 : ℝ) ^ A.card) * (jumpUpper τ A).indicator (fun _ => (1:ℝ)) t from
      funext (pv_expand τ)]
  rw [integral_finset_sum _ (fun A _ => (hint A).const_mul _), Finset.mul_sum]
  apply Finset.sum_congr rfl; intro A _
  rw [integral_const_mul, integral_indicator_const _ (jumpUpper_meas τ A), smul_eq_mul, mul_one]
  have := inner_const_ind r (jumpUpper τ A) (jumpUpper_meas τ A) (measure_ne_top _ _)
  erw [this]
  ring


open Topology in
lemma symm_tendsto (A : Finset ℕ) (U0 : ℕ → ℝ) :
    Tendsto (fun U : ℕ → ℝ => circleVolume ((⋂ k ∈ A, Set.Ici (U k)) ∆ (⋂ k ∈ A, Set.Ici (U0 k))))
      (𝓝 U0) (𝓝 0) := by
  rcases A.eq_empty_or_nonempty with hA | hA
  · subst hA; simp
  have hset : ∀ U : ℕ → ℝ, (⋂ k ∈ A, Set.Ici (U k)) = Set.Ici (A.sup' hA U) := by
    intro U; ext t; simp [Finset.sup'_le_iff]
  simp only [hset]
  have hbound : ∀ U : ℕ → ℝ, circleVolume (Set.Ici (A.sup' hA U) ∆ Set.Ici (A.sup' hA U0)) ≤
      ENNReal.ofReal |A.sup' hA U - A.sup' hA U0| := by
    intro U
    set a := A.sup' hA U; set a0 := A.sup' hA U0
    have hsub : Set.Ici a ∆ Set.Ici a0 ⊆ Set.Icc (min a a0) (max a a0) := by
      intro t ht
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [Set.mem_Ici, not_le] at h1 h2
        exact ⟨le_trans (min_le_left _ _) h1, le_trans h2.le (le_max_right _ _)⟩
      · simp only [Set.mem_Ici, not_le] at h1 h2
        exact ⟨le_trans (min_le_right _ _) h1, le_trans h2.le (le_max_left _ _)⟩
    calc circleVolume (Set.Ici a ∆ Set.Ici a0) ≤ volume (Set.Ici a ∆ Set.Ici a0) :=
          Measure.restrict_apply_le _ _
      _ ≤ volume (Set.Icc (min a a0) (max a a0)) := measure_mono hsub
      _ = ENNReal.ofReal |a - a0| := by rw [Real.volume_Icc, max_sub_min_eq_abs, abs_sub_comm]
  have hcont : Tendsto (fun U : ℕ → ℝ => A.sup' hA U) (𝓝 U0) (𝓝 (A.sup' hA U0)) := by
    have := ContinuousAt.finset_sup'_apply (s := A) (f := fun k (U : ℕ → ℝ) => U k) (x := U0) hA
      (fun k _ => (continuous_apply k).continuousAt)
    exact this
  have hlim : Tendsto (fun U : ℕ → ℝ => ENNReal.ofReal |A.sup' hA U - A.sup' hA U0|) (𝓝 U0) (𝓝 0) := by
    have h1 : Tendsto (fun U : ℕ → ℝ => |A.sup' hA U - A.sup' hA U0|) (𝓝 U0) (𝓝 0) := by
      have := (hcont.sub_const (A.sup' hA U0)).abs
      simpa using this
    simpa using (ENNReal.tendsto_ofReal h1)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun U => zero_le') hbound

lemma pathL2_cont (d : ℕ) (b : Bool) : Continuous (fun U : ℕ → ℝ => pathL2 (d, b, U)) := by
  unfold pathL2
  dsimp only
  apply continuous_finsetSum _ (fun A _ => ?_)
  have hc : Continuous (fun U : ℕ → ℝ => (indicatorConstLp 2
      (Finset.measurableSet_biInter A (fun _ _ => measurableSet_Ici) : MeasurableSet (⋂ k ∈ A, Set.Ici (U k)))
      (measure_ne_top circleVolume _) (1 : ℝ) : CircleL2)) :=
    continuous_indicatorConstLp_set (μ := circleVolume) (p := 2) ENNReal.ofNat_ne_top
      (fun U0 => symm_tendsto A U0)
  exact (continuous_const (y := (spin b * (-2 : ℝ) ^ A.card))).smul hc

lemma pathL2_meas : Measurable pathL2 := by
  apply measurable_from_prod_countable_right
  intro d
  apply measurable_from_prod_countable_right
  intro b
  exact (pathL2_cont d b).measurable

end TFIMPhaseDiagram.Classical.Supplement.P26A
namespace TFIMPhaseDiagram.Classical.P26M
open TFIMPhaseDiagram.Classical Matrix
open scoped Nat

lemma localZ_eq {n : ℕ} (i : Fin n) :
    localPauli .Z i = diagonal (fun a : Bits n => if a i then (-1 : ℂ) else 1) := by
  ext a b
  simp only [localPauli, pauliString, diagonal_apply]
  by_cases hab : a = b
  · subst hab
    simp only [if_true]
    rw [Finset.prod_eq_single i]
    · simp [pauliEntry, QAlgorithms.pauliZ]
    · intro k _ hk; simp [hk, pauliEntry]
    · simp
  · rw [if_neg hab]
    obtain ⟨k, hk⟩ : ∃ k, a k ≠ b k := by
      by_contra h; push Not at h; exact hab (funext h)
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    by_cases hki : k = i
    · simp [hki, pauliEntry, QAlgorithms.pauliZ, diagonal_apply]
      subst hki; simp [hk]
    · simp [hki, pauliEntry, hk]

def flipAt {n : ℕ} (i : Fin n) (a : Bits n) : Bits n := Function.update a i (!(a i))

lemma flipAt_flipAt {n : ℕ} (i : Fin n) (a : Bits n) : flipAt i (flipAt i a) = a := by
  funext k; unfold flipAt; by_cases h : k = i
  · subst h; simp
  · simp [Function.update_of_ne h]

lemma flipAt_comm {n : ℕ} (i j : Fin n) (a : Bits n) : flipAt i (flipAt j a) = flipAt j (flipAt i a) := by
  funext k; unfold flipAt
  by_cases hi : k = i <;> by_cases hj : k = j
  · subst hi; subst hj; rfl
  · subst hi; simp [Function.update_of_ne hj, Function.update_of_ne (Ne.symm hj)]
  · subst hj; simp [Function.update_of_ne hi, Function.update_of_ne (Ne.symm hi)]
  · simp [Function.update_of_ne hi, Function.update_of_ne hj]

lemma localX_eq {n : ℕ} (i : Fin n) :
    localPauli .X i = Matrix.of (fun a b : Bits n => if b = flipAt i a then (1 : ℂ) else 0) := by
  ext a b
  simp only [localPauli, pauliString, Matrix.of_apply]
  by_cases hb : b = flipAt i a
  · rw [if_pos hb]; subst hb
    apply Finset.prod_eq_one; intro k _
    by_cases hk : k = i
    · subst hk; simp [pauliEntry, QAlgorithms.pauliX, flipAt]
    · simp [hk, pauliEntry, flipAt, Function.update_apply, Matrix.one_apply]
  · rw [if_neg hb]
    have : ∃ k, ¬ (if k = i then a k ≠ b k else a k = b k) := by
      by_contra h; push Not at h; apply hb; funext k
      have := h k
      by_cases hk : k = i
      · subst hk; simp only [if_true] at this; unfold flipAt; simp
        cases ha : a k <;> cases hb' : b k <;> simp_all
      · simp only [hk, if_false] at this; unfold flipAt; rw [Function.update_of_ne hk]; exact this.symm
    obtain ⟨k, hk⟩ := this
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    by_cases hki : k = i
    · subst hki; simp only [if_true, not_not] at hk
      simp [pauliEntry, QAlgorithms.pauliX, hk]
    · simp only [hki, if_false] at hk
      simp [hki, pauliEntry, hk]

lemma perm_mul {n : ℕ} (f g : Bits n → Bits n) :
    (Matrix.of (fun a b : Bits n => if b = f a then (1 : ℂ) else 0)) *
      (Matrix.of (fun a b : Bits n => if b = g a then (1 : ℂ) else 0)) =
      Matrix.of (fun a b : Bits n => if b = g (f a) then (1 : ℂ) else 0) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']; simp

lemma X_comm {n : ℕ} (i j : Fin n) : Commute (localPauli .X i) (localPauli .X j) := by
  unfold Commute SemiconjBy
  rw [localX_eq, localX_eq, perm_mul, perm_mul]
  simp only [flipAt_comm j i]

lemma X_sq {n : ℕ} (i : Fin n) : localPauli .X i * localPauli .X i = 1 := by
  rw [localX_eq, perm_mul]
  ext a b; simp [flipAt_flipAt, Matrix.one_apply, eq_comm]

lemma pow_inv {n : ℕ} (A : QMat n) (hA : A * A = 1) (k : ℕ) : A ^ k = if Even k then 1 else A := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    by_cases hk : Even k
    · rw [if_pos hk, if_neg (by rw [Nat.even_add_one]; exact not_not.2 hk), one_mul]
    · rw [if_neg hk, if_pos (by rw [Nat.even_add_one]; exact hk), hA]

lemma hasSum_even_cosh (t : ℝ) :
    HasSum (fun k : ℕ => if Even k then t ^ k / (k ! : ℝ) else 0) (Real.cosh t) := by
  rw [← (Function.Injective.hasSum_iff (g := fun m : ℕ => 2 * m) (fun a b h => by simpa using h) _)]
  · have e : (fun k : ℕ => if Even k then t ^ k / (k ! : ℝ) else 0) ∘ (fun m : ℕ => 2 * m) =
        fun m => t ^ (2 * m) / ((2 * m) ! : ℝ) := by
      funext m; simp
    rw [e]; exact Real.hasSum_cosh t
  · intro x hx; rw [if_neg]; rintro ⟨m, hm⟩; exact hx ⟨m, by simp only; omega⟩

lemma hasSum_odd_sinh (t : ℝ) :
    HasSum (fun k : ℕ => if Even k then 0 else t ^ k / (k ! : ℝ)) (Real.sinh t) := by
  rw [← (Function.Injective.hasSum_iff (g := fun m : ℕ => 2 * m + 1) (fun a b h => by simpa using h) _)]
  · have e : (fun k : ℕ => if Even k then 0 else t ^ k / (k ! : ℝ)) ∘ (fun m : ℕ => 2 * m + 1) =
        fun m => t ^ (2 * m + 1) / ((2 * m + 1) ! : ℝ) := by
      funext m; simp [Nat.even_add_one]
    rw [e]; exact Real.hasSum_sinh t
  · intro x hx; rw [if_pos]; by_contra h
    obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.1 h
    exact hx ⟨m, by simp only; omega⟩

lemma exp_inv {n : ℕ} (A : QMat n) (hA : A * A = 1) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • A) = ((Real.cosh t : ℝ) : ℂ) • (1 : QMat n) + ((Real.sinh t : ℝ) : ℂ) • A := by
  rw [NormedSpace.exp_eq_tsum ℂ]
  apply HasSum.tsum_eq
  have h1 := (Complex.hasSum_ofReal.2 (hasSum_even_cosh t)).smul_const (1 : QMat n)
  have h2 := (Complex.hasSum_ofReal.2 (hasSum_odd_sinh t)).smul_const A
  have e : (fun k : ℕ => ((k ! : ℂ)⁻¹) • (((t : ℂ) • A) ^ k)) = fun k =>
      ((if Even k then t ^ k / (k ! : ℝ) else 0 : ℝ) : ℂ) • (1 : QMat n) +
        ((if Even k then 0 else t ^ k / (k ! : ℝ) : ℝ) : ℂ) • A := by
    funext k
    rw [smul_pow, pow_inv A hA k, smul_smul]
    by_cases hk : Even k
    · rw [if_pos hk, if_pos hk, if_pos hk]; simp; ring
    · rw [if_neg hk, if_neg hk, if_neg hk]; simp; congr 1; ring
  rw [e]
  exact h1.add h2


instance u01_prob' : IsProbabilityMeasure TFIMPhaseDiagram.Classical.uniform01 :=
  ⟨by simp [TFIMPhaseDiagram.Classical.uniform01]⟩

lemma mass_nonneg (η : ℝ) (hη : 0 ≤ η) (p : Bool) (d : ℕ) : 0 ≤ parityMass η p d := by
  unfold parityMass
  split_ifs <;> try positivity

lemma mass_hasSum (η : ℝ) (hη : 0 ≤ η) (p : Bool) : HasSum (fun d => parityMass η p d) 1 := by
  by_cases h0 : η = 0
  · subst h0
    have : (fun d => parityMass 0 p d) = fun d => if d = (if p then 1 else 0) then 1 else 0 := by
      funext d; simp [parityMass]
    rw [this]
    convert hasSum_ite_eq (if p then 1 else 0) (1:ℝ)
  have hpos : 0 < η := lt_of_le_of_ne hη (Ne.symm h0)
  cases p
  · have hc := (Real.hasSum_cosh η).div_const (Real.cosh η)
    rw [div_self (Real.cosh_pos η).ne'] at hc
    rw [← (Function.Injective.hasSum_iff (g := fun n : ℕ => 2 * n) (fun a b h => by simpa using h) _)]
    · have e : (fun d => parityMass η false d) ∘ (fun n : ℕ => 2 * n) =
          fun i => η ^ (2 * i) / ↑(2 * i)! / Real.cosh η := by
        funext n; simp only [Function.comp, parityMass, h0, if_false, Bool.false_eq_true]
        rw [if_pos (by omega)]; field_simp
      rw [e]; exact hc
    · intro x hx
      simp only [parityMass, h0, if_false, Bool.false_eq_true]
      rw [if_neg]; intro h; exact hx ⟨x / 2, by show 2 * (x / 2) = x; omega⟩
  · have hs : 0 < Real.sinh η := Real.sinh_pos_iff.2 hpos
    have hc := (Real.hasSum_sinh η).div_const (Real.sinh η)
    rw [div_self hs.ne'] at hc
    rw [← (Function.Injective.hasSum_iff (g := fun n : ℕ => 2 * n + 1) (fun a b h => by simpa using h) _)]
    · have e : (fun d => parityMass η true d) ∘ (fun n : ℕ => 2 * n + 1) =
          fun i => η ^ (2 * i + 1) / ↑(2 * i + 1)! / Real.sinh η := by
        funext n; simp only [Function.comp, parityMass, h0, if_false, if_true]
        rw [if_pos (by omega)]; field_simp
      rw [e]; exact hc
    · intro x hx
      simp only [parityMass, h0, if_false, if_true]
      rw [if_neg]; intro h; exact hx ⟨x / 2, by show 2 * (x / 2) + 1 = x; omega⟩

lemma parityLaw_prob (η : ℝ) (hη : 0 ≤ η) (p : Bool) : IsProbabilityMeasure (parityLaw η p) := by
  constructor
  unfold parityLaw
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (mass_nonneg η hη p) (mass_hasSum η hη p).summable,
    (mass_hasSum η hη p).tsum_eq, ENNReal.ofReal_one]

instance bern_prob : IsProbabilityMeasure (finiteLaw (fun _ : Bool => (1/2 : ℝ))) := by
  constructor
  unfold finiteLaw
  simp only [Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num)]; norm_num

lemma pathLaw_prob (η : ℝ) (hη : 0 ≤ η) (p : Bool) : IsProbabilityMeasure (pathLaw η p) := by
  haveI := parityLaw_prob η hη p
  unfold pathLaw; infer_instance


abbrev Zs : QMat 1 := localPauli .Z 0
abbrev Xs : QMat 1 := localPauli .X 0

lemma sum_bits1 (f : Bits 1 → ℂ) : ∑ a, f a = f (fun _ => false) + f (fun _ => true) := by
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]
  simp only [Equiv.funUnique_symm_apply]
  rw [add_comm]; rfl

lemma ZZ : Zs * Zs = 1 := by
  show localPauli .Z 0 * localPauli .Z 0 = 1
  rw [localZ_eq, diagonal_mul_diagonal]
  ext a b; simp only [diagonal_apply, Matrix.one_apply]
  split_ifs <;> simp

lemma ZX_anti : Zs * Xs + Xs * Zs = 0 := by
  show localPauli .Z 0 * localPauli .X 0 + localPauli .X 0 * localPauli .Z 0 = 0
  rw [localZ_eq, localX_eq]
  ext a b
  simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply,
    Matrix.zero_apply]
  by_cases hb : b = flipAt 0 a
  · subst hb; simp only [if_true, mul_one, one_mul]
    simp only [flipAt, Function.update_self]
    cases a 0 <;> simp
  · simp [hb]

lemma tr_Z : Matrix.trace Zs = 0 := by
  show Matrix.trace (localPauli .Z (0 : Fin 1)) = 0
  rw [localZ_eq, trace_diagonal, sum_bits1]; simp

lemma tr_X : Matrix.trace Xs = 0 := by
  show Matrix.trace (localPauli .X (0 : Fin 1)) = 0
  rw [localX_eq]; unfold Matrix.trace; rw [sum_bits1]
  simp only [Matrix.diag, Matrix.of_apply]
  have h1 : (fun _ : Fin 1 => false) ≠ flipAt 0 (fun _ => false) := fun h => by
    have := congrFun h 0; simp [flipAt] at this
  have h2 : (fun _ : Fin 1 => true) ≠ flipAt 0 (fun _ => true) := fun h => by
    have := congrFun h 0; simp [flipAt] at this
  rw [if_neg h1, if_neg h2]; simp

lemma tr_one : Matrix.trace (1 : QMat 1) = 2 := by
  rw [Matrix.trace_one]; simp

lemma sq_AB (a b : ℂ) : (a • Zs + b • Xs) * (a • Zs + b • Xs) = (a ^ 2 + b ^ 2) • (1 : QMat 1) := by
  have e : (a • Zs + b • Xs) * (a • Zs + b • Xs) =
      (a * a) • (Zs * Zs) + (a * b) • (Zs * Xs + Xs * Zs) + (b * b) • (Xs * Xs) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]
    rw [mul_comm b a]; abel
  rw [e, ZZ, ZX_anti, X_sq]
  simp only [smul_zero, add_zero]
  rw [← add_smul]; ring_nf

lemma tr_exp_A (r η : ℝ) (hη : 0 < η) :
    Matrix.trace (NormedSpace.exp ((r : ℂ) • Zs + (η : ℂ) • Xs)) =
      ((2 * Real.cosh (Real.sqrt (η ^ 2 + r ^ 2)) : ℝ) : ℂ) := by
  set R := Real.sqrt (η ^ 2 + r ^ 2)
  have hR : 0 < R := Real.sqrt_pos.2 (by positivity)
  set A := (r : ℂ) • Zs + (η : ℂ) • Xs
  set B := ((1 / R : ℝ) : ℂ) • A
  have hB : B * B = 1 := by
    simp only [B, A]
    rw [smul_mul_smul_comm, sq_AB, smul_smul]
    have : ((1 / R : ℝ) : ℂ) * ((1 / R : ℝ) : ℂ) * ((r : ℂ) ^ 2 + (η : ℂ) ^ 2) = 1 := by
      have hR2 : R ^ 2 = η ^ 2 + r ^ 2 := Real.sq_sqrt (by positivity)
      have : ((r : ℂ) ^ 2 + (η : ℂ) ^ 2) = ((R ^ 2 : ℝ) : ℂ) := by rw [hR2]; push_cast; ring
      rw [this]; push_cast
      have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
      field_simp
    rw [this, one_smul]
  have hA : A = (R : ℂ) • B := by
    simp only [B]; rw [smul_smul]; push_cast
    rw [mul_one_div_cancel (by exact_mod_cast hR.ne'), one_smul]
  rw [hA, exp_inv B hB R, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, tr_one]
  have htB : Matrix.trace B = 0 := by
    simp only [B, A]; rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      tr_Z, tr_X]; simp
  rw [htB]; push_cast; ring

lemma tr_exp_X (η : ℝ) :
    Matrix.trace (NormedSpace.exp ((η : ℂ) • Xs)) = ((2 * Real.cosh η : ℝ) : ℂ) := by
  rw [exp_inv Xs (X_sq 0) η, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, tr_one, tr_X]
  push_cast; ring

end TFIMPhaseDiagram.Classical.P26M
namespace TFIMPhaseDiagram.Classical.Supplement.P26F
open TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.Supplement

lemma circleVolume_univ : circleVolume.real Set.univ = 1 := by
  unfold circleVolume
  simp [Measure.real]

end TFIMPhaseDiagram.Classical.Supplement.P26F

namespace TFIMPhaseDiagram.Classical.Supplement.P30
open TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.Supplement

lemma pathValue_abs (σ : PathData) (t : ℝ) : |pathValue σ t| = 1 := by
  unfold pathValue spin
  rcases neg_one_pow_eq_or ℝ ((Finset.range σ.1).filter (fun k => σ.2.2 k ≤ t)).card with h | h <;>
    split_ifs <;> simp [h]


lemma f_int (f : CircleL2) : Integrable (fun t => f t) circleVolume :=
  (Lp.memLp f).integrable (by norm_num)

lemma ind_mul (f : ℝ → ℝ) (S : Set ℝ) :
    (fun t => f t * S.indicator (fun _ => (1:ℝ)) t) = S.indicator f := by
  funext t
  by_cases h : t ∈ S
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, mul_one]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]

lemma inner_ind_gen (f : CircleL2) (S : Set ℝ) (hs : MeasurableSet S) (hμs : circleVolume S ≠ ⊤) :
    inner ℝ (indicatorConstLp 2 hs hμs (1:ℝ)) f = ∫ t, f t * S.indicator (fun _ => (1:ℝ)) t ∂circleVolume := by
  rw [L2.inner_indicatorConstLp_one, ind_mul, integral_indicator hs]

lemma inner_gen (f : CircleL2) (τ : PathData) :
    inner ℝ f (pathL2 τ) = ∫ t, f t * pathValue τ t ∂circleVolume := by
  unfold pathL2
  rw [inner_sum]
  simp only [inner_smul_right]
  have hint : ∀ A : Finset ℕ, Integrable (fun t => f t * (jumpUpper τ A).indicator (fun _ => (1:ℝ)) t)
      circleVolume := fun A => by
    rw [ind_mul (fun t => f t)]; exact (f_int f).indicator (P26A.jumpUpper_meas τ A)
  rw [show (fun t => f t * pathValue τ t) = fun t => ∑ A ∈ (Finset.range τ.1).powerset,
      (spin τ.2.1 * (-2 : ℝ) ^ A.card) * (f t * (jumpUpper τ A).indicator (fun _ => (1:ℝ)) t) from
      funext fun t => by rw [P26A.pv_expand, Finset.mul_sum]; congr 1; funext A; ring]
  rw [integral_finsetSum _ (fun A _ => (hint A).const_mul _)]
  apply Finset.sum_congr rfl; intro A _
  rw [integral_const_mul]
  congr 1
  rw [real_inner_comm]
  erw [inner_ind_gen f (jumpUpper τ A) (P26A.jumpUpper_meas τ A) (measure_ne_top _ _)]


end TFIMPhaseDiagram.Classical.Supplement.P30

namespace TFIMPhaseDiagram.Classical.K57D
open TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.Supplement

lemma normsq (g : CircleL2) : ‖g‖ ^ 2 = ∫ t, (g t) ^ 2 ∂circleVolume := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  congr 1; funext t; simp [sq]

lemma l1_le_l2 (u : CircleL2) : ∫ t, |u t| ∂circleVolume ≤ ‖u‖ := by
  have hi := (P30.f_int u).abs
  have hi2 : Integrable (fun t => (|u t|) ^ 2) circleVolume := by
    simp only [sq_abs]; exact (Lp.memLp u).integrable_sq
  set c := ∫ t, |u t| ∂circleVolume
  have h0 : 0 ≤ ∫ t, (|u t| - c) ^ 2 ∂circleVolume := integral_nonneg fun t => sq_nonneg _
  have e : (fun t => (|u t| - c) ^ 2) = fun t => ((|u t|) ^ 2 - 2 * c * |u t|) + c ^ 2 := by
    funext t; ring
  have h1 : Integrable (fun t => (|u t|) ^ 2 - 2 * c * |u t|) circleVolume := hi2.sub (hi.const_mul _)
  rw [e, integral_add h1 (integrable_const _), integral_sub hi2 (hi.const_mul _), integral_const_mul] at h0
  simp only [sq_abs, integral_const, P26F.circleVolume_univ, smul_eq_mul, one_mul] at h0
  rw [← normsq] at h0
  have hc0 : 0 ≤ c := integral_nonneg fun t => abs_nonneg _
  nlinarith [norm_nonneg u]

end TFIMPhaseDiagram.Classical.K57D

namespace TFIMPhaseDiagram.Classical.VT
open TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.Supplement MeasureTheory Filter Topology

lemma path_norm_le (τ : PathData) : ‖pathL2 τ‖ ≤ 1 := by
  have h1 : ‖pathL2 τ‖ ^ 2 ≤ ‖pathL2 τ‖ := by
    rw [← real_inner_self_eq_norm_sq, Supplement.P30.inner_gen]
    refine (le_abs_self _).trans ((abs_integral_le_integral_abs).trans ?_)
    refine le_trans ?_ (K57D.l1_le_l2 (pathL2 τ))
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      (Supplement.P30.f_int _).abs
    exact Filter.Eventually.of_forall fun t => by
      show |(pathL2 τ : CircleL2) t * pathValue τ t| ≤ |(pathL2 τ : CircleL2) t|
      rw [abs_mul, Supplement.P30.pathValue_abs, mul_one]
  nlinarith [norm_nonneg (pathL2 τ)]


instance fact2 : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
instance sc2 : SecondCountableTopology CircleL2 := MeasureTheory.Lp.SecondCountableTopology

lemma nu_out (η : ℝ) : nuL2 η {x : CircleL2 | 1 < ‖x‖} = 0 := by
  unfold nuL2
  rw [Measure.map_apply Supplement.P26A.pathL2_meas (isOpen_lt continuous_const continuous_norm).measurableSet]
  have : pathL2 ⁻¹' {x : CircleL2 | 1 < ‖x‖} = ∅ := by
    ext τ; simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    exact path_norm_le τ
  rw [this, measure_empty]

lemma isOpenD_iff (G : Set CircleL2) :
    MFGLimit.LDP.IsOpenD (edist : CircleL2 → CircleL2 → ENNReal) G ↔ IsOpen G := by
  rw [EMetric.isOpen_iff]
  unfold MFGLimit.LDP.IsOpenD
  constructor
  · intro h x hx
    obtain ⟨ε, hε, hsub⟩ := h x hx
    exact ⟨ε, hε, fun y hy => hsub (by simpa [EMetric.mem_ball, edist_comm] using hy)⟩
  · intro h x hx
    obtain ⟨ε, hε, hsub⟩ := h x hx
    exact ⟨ε, hε, fun y hy => hsub (by simpa [EMetric.mem_ball, edist_comm] using hy)⟩

lemma isClosedD_iff (C : Set CircleL2) :
    MFGLimit.LDP.IsClosedD (edist : CircleL2 → CircleL2 → ENNReal) C ↔ IsClosed C := by
  unfold MFGLimit.LDP.IsClosedD
  rw [isOpenD_iff, isOpen_compl_iff]

end TFIMPhaseDiagram.Classical.VT

namespace TFIMPhaseDiagram.Classical.CRG

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

def Zf (ν : Measure E) (f : E) : ℝ := ∫ x, Real.exp (inner ℝ f x) ∂ν
def Lam (ν : Measure E) (f : E) : ℝ := Real.log (Zf ν f)
def avg {n : ℕ} (σ : Fin n → E) : E := (n : ℝ)⁻¹ • ∑ i, σ i

lemma inner_bound (f x : E) (hx : ‖x‖ ≤ 1) : |inner ℝ f x| ≤ ‖f‖ :=
  (abs_real_inner_le_norm f x).trans (by nlinarith [norm_nonneg f])

lemma exp_le (f x : E) (hx : ‖x‖ ≤ 1) : Real.exp (inner ℝ f x) ≤ Real.exp ‖f‖ :=
  Real.exp_le_exp.2 ((le_abs_self _).trans (inner_bound f x hx))

lemma exp_ge (f x : E) (hx : ‖x‖ ≤ 1) : Real.exp (-‖f‖) ≤ Real.exp (inner ℝ f x) :=
  Real.exp_le_exp.2 (by have := inner_bound f x hx; rw [abs_le] at this; linarith)

lemma meas_exp (f : E) : Measurable (fun x : E => Real.exp (inner ℝ f x)) :=
  Real.measurable_exp.comp (continuous_const.inner continuous_id).measurable

variable (ν : Measure E) [IsProbabilityMeasure ν]

lemma int_exp (hν : ∀ᵐ x ∂ν, ‖x‖ ≤ 1) (f : E) : Integrable (fun x => Real.exp (inner ℝ f x)) ν := by
  refine Integrable.of_bound (meas_exp f).aestronglyMeasurable (Real.exp ‖f‖) ?_
  filter_upwards [hν] with x hx
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact exp_le f x hx

lemma Zf_le (hν : ∀ᵐ x ∂ν, ‖x‖ ≤ 1) (f : E) : Zf ν f ≤ Real.exp ‖f‖ := by
  unfold Zf
  calc ∫ x, Real.exp (inner ℝ f x) ∂ν ≤ ∫ _x, Real.exp ‖f‖ ∂ν :=
        integral_mono_ae (int_exp ν hν f) (integrable_const _) (by filter_upwards [hν] with x hx using exp_le f x hx)
    _ = Real.exp ‖f‖ := by simp

lemma Zf_ge (hν : ∀ᵐ x ∂ν, ‖x‖ ≤ 1) (f : E) : Real.exp (-‖f‖) ≤ Zf ν f := by
  unfold Zf
  calc Real.exp (-‖f‖) = ∫ _x, Real.exp (-‖f‖) ∂ν := by simp
    _ ≤ ∫ x, Real.exp (inner ℝ f x) ∂ν :=
        integral_mono_ae (integrable_const _) (int_exp ν hν f) (by filter_upwards [hν] with x hx using exp_ge f x hx)

lemma Zf_pos (hν : ∀ᵐ x ∂ν, ‖x‖ ≤ 1) (f : E) : 0 < Zf ν f :=
  lt_of_lt_of_le (Real.exp_pos _) (Zf_ge ν hν f)

lemma Lam_le (hν : ∀ᵐ x ∂ν, ‖x‖ ≤ 1) (f : E) : Lam ν f ≤ ‖f‖ := by
  unfold Lam
  calc Real.log (Zf ν f) ≤ Real.log (Real.exp ‖f‖) := Real.log_le_log (Zf_pos ν hν f) (Zf_le ν hν f)
    _ = ‖f‖ := Real.log_exp _

lemma Lam_ge (hν : ∀ᵐ x ∂ν, ‖x‖ ≤ 1) (f : E) : -‖f‖ ≤ Lam ν f := by
  unfold Lam
  calc -‖f‖ = Real.log (Real.exp (-‖f‖)) := (Real.log_exp _).symm
    _ ≤ Real.log (Zf ν f) := Real.log_le_log (Real.exp_pos _) (Zf_ge ν hν f)

lemma Lam_zero : Lam ν 0 = 0 := by
  simp [Lam, Zf]

lemma Zf_mul_le (hν : ∀ᵐ x ∂ν, ‖x‖ ≤ 1) (f g : E) : Zf ν f ≤ Zf ν g * Real.exp ‖f - g‖ := by
  unfold Zf
  rw [← integral_mul_const]
  apply integral_mono_ae (int_exp ν hν f) ((int_exp ν hν g).mul_const _)
  filter_upwards [hν] with x hx
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have := (le_abs_self _).trans (inner_bound (f - g) x hx)
  rw [inner_sub_left] at this
  linarith

lemma Lam_lip (hν : ∀ᵐ x ∂ν, ‖x‖ ≤ 1) (f g : E) : |Lam ν f - Lam ν g| ≤ ‖f - g‖ := by
  have h1 : Lam ν f ≤ Lam ν g + ‖f - g‖ := by
    unfold Lam
    rw [← Real.log_exp ‖f - g‖, ← Real.log_mul (Zf_pos ν hν g).ne' (Real.exp_pos _).ne']
    exact Real.log_le_log (Zf_pos ν hν f) (Zf_mul_le ν hν f g)
  have h2 : Lam ν g ≤ Lam ν f + ‖g - f‖ := by
    unfold Lam
    rw [← Real.log_exp ‖g - f‖, ← Real.log_mul (Zf_pos ν hν f).ne' (Real.exp_pos _).ne']
    exact Real.log_le_log (Zf_pos ν hν g) (Zf_mul_le ν hν g f)
  rw [norm_sub_rev g f] at h2
  rw [abs_le]; constructor <;> linarith

lemma Lam_cont (hν : ∀ᵐ x ∂ν, ‖x‖ ≤ 1) : Continuous (Lam ν) := by
  refine (LipschitzWith.of_dist_le_mul fun f g => ?_).continuous (K := 1)
  rw [Real.dist_eq, dist_eq_norm]; simpa using Lam_lip ν hν f g

lemma exp_mid (u v c : ℝ) : Real.exp ((u + v) / 2) ≤ (Real.exp (u + c) + Real.exp (v - c)) / 2 := by
  have h := sq_nonneg (Real.exp ((u + c) / 2) - Real.exp ((v - c) / 2))
  have e1 : Real.exp ((u + c) / 2) ^ 2 = Real.exp (u + c) := by rw [sq, ← Real.exp_add]; congr 1; ring
  have e2 : Real.exp ((v - c) / 2) ^ 2 = Real.exp (v - c) := by rw [sq, ← Real.exp_add]; congr 1; ring
  have e3 : Real.exp ((u + c) / 2) * Real.exp ((v - c) / 2) = Real.exp ((u + v) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  nlinarith

lemma Lam_mid (hν : ∀ᵐ x ∂ν, ‖x‖ ≤ 1) (f g : E) :
    Lam ν ((1/2 : ℝ) • (f + g)) ≤ (Lam ν f + Lam ν g) / 2 := by
  set c := (Lam ν g - Lam ν f) / 2
  have hZ : Zf ν ((1/2 : ℝ) • (f + g)) ≤ (Real.exp c * Zf ν f + Real.exp (-c) * Zf ν g) / 2 := by
    unfold Zf
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((int_exp ν hν f).const_mul _)
      ((int_exp ν hν g).const_mul _), ← integral_div]
    apply integral_mono_ae (int_exp ν hν _) ((((int_exp ν hν f).const_mul _).add
      ((int_exp ν hν g).const_mul _)).div_const _)
    filter_upwards with x
    have h1 := exp_mid (inner ℝ f x) (inner ℝ g x) c
    have e1 : Real.exp (inner ℝ f x + c) = Real.exp c * Real.exp (inner ℝ f x) := by
      rw [Real.exp_add, mul_comm]
    have e2 : Real.exp (inner ℝ g x - c) = Real.exp (-c) * Real.exp (inner ℝ g x) := by
      rw [sub_eq_add_neg, Real.exp_add, mul_comm]
    have e3 : inner ℝ ((1/2:ℝ) • (f + g)) x = (inner ℝ f x + inner ℝ g x) / 2 := by
      rw [real_inner_smul_left, inner_add_left]; ring
    rw [e3]; rw [e1, e2] at h1; exact h1
  have hf : Real.exp (Lam ν f) = Zf ν f := Real.exp_log (Zf_pos ν hν f)
  have hg : Real.exp (Lam ν g) = Zf ν g := Real.exp_log (Zf_pos ν hν g)
  have hR : (Real.exp c * Zf ν f + Real.exp (-c) * Zf ν g) / 2 = Real.exp ((Lam ν f + Lam ν g) / 2) := by
    rw [← hf, ← hg, ← Real.exp_add, ← Real.exp_add]
    have e : c + Lam ν f = (Lam ν f + Lam ν g) / 2 := by simp only [c]; ring
    have e' : -c + Lam ν g = (Lam ν f + Lam ν g) / 2 := by simp only [c]; ring
    rw [e, e']; ring
  rw [hR] at hZ
  unfold Lam
  calc Real.log (Zf ν ((1/2 : ℝ) • (f + g))) ≤ Real.log (Real.exp ((Lam ν f + Lam ν g) / 2)) :=
        Real.log_le_log (Zf_pos ν hν _) hZ
    _ = _ := Real.log_exp _

section Prod
variable (ν : Measure E) [IsProbabilityMeasure ν]

abbrev P (n : ℕ) : Measure (Fin n → E) := Measure.pi (fun _ : Fin n => ν)

lemma ae_all (hν : ∀ᵐ x ∂ν, ‖x‖ ≤ 1) (n : ℕ) : ∀ᵐ σ ∂(P ν n), ∀ i, ‖σ i‖ ≤ 1 := by
  rw [ae_all_iff]
  intro i
  exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => ν) (i := i)).eventually hν

lemma sum_inner (n : ℕ) (hn : 0 < n) (f : E) (σ : Fin n → E) :
    ∑ i, inner ℝ f (σ i) = n * inner ℝ f (avg σ) := by
  unfold avg
  rw [real_inner_smul_right, inner_sum, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hn.ne'), one_mul]

lemma prod_exp (n : ℕ) (f : E) (σ : Fin n → E) :
    ∏ i, Real.exp (inner ℝ f (σ i)) = Real.exp (∑ i, inner ℝ f (σ i)) :=
  (Real.exp_sum _ _).symm

lemma prod_formula (n : ℕ) (f : E) :
    ∫ σ, ∏ i, Real.exp (inner ℝ f (σ i)) ∂(P ν n) = Zf ν f ^ n := by
  have := integral_fintype_prod_eq_pow (ι := Fin n) (fun x : E => Real.exp (inner ℝ f x)) (μ := ν)
  rw [Fintype.card_fin] at this
  exact this

lemma int_prod (hν : ∀ᵐ x ∂ν, ‖x‖ ≤ 1) (n : ℕ) (f : E) :
    Integrable (fun σ : Fin n → E => ∏ i, Real.exp (inner ℝ f (σ i))) (P ν n) :=
  Integrable.fintype_prod (f := fun _ x => Real.exp (inner ℝ f x)) (fun _ => int_exp ν hν f)

lemma meas_avg (n : ℕ) : Measurable (fun σ : Fin n → E => avg σ) := by
  unfold avg
  have hs : Measurable (fun σ : Fin n → E => ∑ i, σ i) :=
    Finset.measurable_sum (f := fun i (σ : Fin n → E) => σ i) _ (fun i _ => measurable_pi_apply i)
  exact hs.const_smul ((n : ℝ)⁻¹)

/-- Chernoff bound for a half-space. -/
lemma chernoff (hν : ∀ᵐ x ∂ν, ‖x‖ ≤ 1) (n : ℕ) (hn : 0 < n) (f : E) (a : ℝ) :
    (P ν n).real {σ | a ≤ inner ℝ f (avg σ)} ≤ Real.exp (-(n * (a - Lam ν f))) := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hM := mul_meas_ge_le_integral_of_nonneg (μ := P ν n)
    (Filter.Eventually.of_forall fun σ => (Finset.prod_pos fun i _ => Real.exp_pos _).le)
    (int_prod ν hν n f) (Real.exp (n * a))
  rw [prod_formula] at hM
  have hsub : {σ : Fin n → E | a ≤ inner ℝ f (avg σ)} ⊆
      {σ | Real.exp (n * a) ≤ ∏ i, Real.exp (inner ℝ f (σ i))} := by
    intro σ hσ
    simp only [Set.mem_setOf_eq] at *
    rw [prod_exp, sum_inner n hn]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hσ hnR.le)
  have h1 := measureReal_mono hsub (μ := P ν n)
  have hZ : Zf ν f ^ n = Real.exp (n * Lam ν f) := by
    rw [Real.exp_nat_mul, Lam, Real.exp_log (Zf_pos ν hν f)]
  rw [hZ] at hM
  have h2 : (P ν n).real {σ | Real.exp (n * a) ≤ ∏ i, Real.exp (inner ℝ f (σ i))} ≤
      Real.exp (n * Lam ν f) / Real.exp (n * a) := by
    rw [le_div_iff₀ (Real.exp_pos _), mul_comm]; exact hM
  refine h1.trans (h2.trans (le_of_eq ?_))
  rw [← Real.exp_sub]; congr 1; ring

end Prod

section Upper
variable (ν : Measure E) [IsProbabilityMeasure ν]

def Irate (y : E) : EReal := ⨆ f : E, ((inner ℝ f y - Lam ν f : ℝ) : EReal)

lemma compact_bound (hν : ∀ᵐ x ∂ν, ‖x‖ ≤ 1) (K : Set E) (hK : IsCompact K) (α : ℝ)
    (hα : ∀ y ∈ K, (α : EReal) < Irate ν y) :
    ∃ N : ℕ, ∀ n : ℕ, 0 < n → (P ν n).real {σ | avg σ ∈ K} ≤ N * Real.exp (-(n * α)) := by
  have hex : ∀ y, ∃ f : E, y ∈ K → α < inner ℝ f y - Lam ν f := by
    intro y
    by_cases hy : y ∈ K
    · obtain ⟨f, hf⟩ := lt_iSup_iff.1 (hα y hy)
      exact ⟨f, fun _ => EReal.coe_lt_coe_iff.1 hf⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose F hF using hex
  set d : E → ℝ := fun y => (inner ℝ (F y) y - Lam ν (F y) - α) / 2 with hd
  set U : E → Set E := fun y => {z | inner ℝ (F y) y - d y < inner ℝ (F y) z} with hU
  have hUn : ∀ y ∈ K, U y ∈ 𝓝 y := by
    intro y hy
    apply IsOpen.mem_nhds (isOpen_lt continuous_const (continuous_const.inner continuous_id))
    show inner ℝ (F y) y - d y < inner ℝ (F y) y
    have := hF y hy
    have : 0 < d y := by simp only [hd]; linarith
    linarith
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover U hUn
  refine ⟨t.card, fun n hn => ?_⟩
  have hsub : {σ : Fin n → E | avg σ ∈ K} ⊆
      ⋃ y ∈ t, {σ | inner ℝ (F y) y - d y ≤ inner ℝ (F y) (avg σ)} := by
    intro σ hσ
    have := hcov hσ
    simp only [Set.mem_iUnion] at this ⊢
    obtain ⟨y, hy, hU'⟩ := this
    refine ⟨y, hy, ?_⟩
    have h' : avg σ ∈ U y := hU'
    simp only [hU, Set.mem_setOf_eq] at h' ⊢
    exact h'.le
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  calc ∑ y ∈ t, (P ν n).real {σ | inner ℝ (F y) y - d y ≤ inner ℝ (F y) (avg σ)}
      ≤ ∑ y ∈ t, Real.exp (-(n * α)) := by
        apply Finset.sum_le_sum
        intro y hy
        refine (chernoff ν hν n hn (F y) _).trans (Real.exp_le_exp.2 ?_)
        have := hF y (htK y hy)
        have h2 : α ≤ inner ℝ (F y) y - d y - Lam ν (F y) := by simp only [hd]; linarith
        have := mul_le_mul_of_nonneg_left h2 hnR.le
        linarith
    _ = t.card * Real.exp (-(n * α)) := by rw [Finset.sum_const, nsmul_eq_mul]

end Upper

section Tight
variable (ν : Measure E) [IsProbabilityMeasure ν]

lemma avg_norm (n : ℕ) (σ : Fin n → E) (h : ∀ i, ‖σ i‖ ≤ 1) : ‖avg σ‖ ≤ 1 := by
  unfold avg
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  rw [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [inv_mul_le_iff₀ hn', mul_one]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖σ i‖ ≤ ∑ _i : Fin n, (1:ℝ) := Finset.sum_le_sum fun i _ => h i
    _ = n := by simp

lemma tb_of_approx (T : Set E) (H : ℕ → Set E) (hH : ∀ m, TotallyBounded (H m))
    (hne : ∀ m, (H m).Nonempty)
    (hT : ∀ z ∈ T, ∀ m : ℕ, Metric.infDist z (H m) ≤ 1 / ((m:ℝ) + 1)) : TotallyBounded T := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨t, htf, hcov⟩ := Metric.totallyBounded_iff.1 (hH m) (ε/2) (half_pos hε)
  refine ⟨t, htf, fun z hz => ?_⟩
  have h1 := hT z hz m
  obtain ⟨h, hh, hd⟩ := (Metric.infDist_lt_iff (hne m)).1 (lt_of_le_of_lt h1 hm)
  have := hcov hh
  simp only [Set.mem_iUnion, Metric.mem_ball] at this ⊢
  obtain ⟨y, hy, hyd⟩ := this
  exact ⟨y, hy, by linarith [dist_triangle z h y]⟩

def cnt (C : Set E) {n : ℕ} (σ : Fin n → E) : ℝ := ∑ i, Cᶜ.indicator (fun _ => (1:ℝ)) (σ i)

lemma count_bound (C : Set E) (hC : MeasurableSet C) (c : ℝ) (hc : 0 ≤ c)
    (hpC : ν.real Cᶜ ≤ Real.exp (-c)) (n M : ℕ) (hM : 0 < M) :
    (P ν n).real {σ | (n:ℝ) / M ≤ cnt C σ} ≤ 2 ^ n * Real.exp (-(c * n / M)) := by
  set g : E → ℝ := fun x => Real.exp (c * Cᶜ.indicator (fun _ => (1:ℝ)) x) with hg
  have hgm : Measurable g :=
    Real.measurable_exp.comp (measurable_const.mul (measurable_const.indicator hC.compl))
  have hgb : ∀ x, g x ≤ 1 + Real.exp c * Cᶜ.indicator (fun _ => (1:ℝ)) x := by
    intro x
    by_cases hx : x ∈ C
    · have : x ∉ Cᶜ := fun h => h hx
      simp [hg, Set.indicator_of_notMem this]
    · have : x ∈ Cᶜ := hx
      simp [hg, Set.indicator_of_mem this]
  have hgi : Integrable g ν := by
    refine Integrable.of_bound hgm.aestronglyMeasurable (Real.exp c) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.2
    by_cases hx : x ∈ Cᶜ
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx, hc]
  have hint : ∫ x, g x ∂ν ≤ 2 := by
    have hi2 : Integrable (fun x => 1 + Real.exp c * Cᶜ.indicator (fun _ => (1:ℝ)) x) ν :=
      (integrable_const _).add ((integrable_const (1:ℝ)).indicator hC.compl |>.const_mul _)
    calc ∫ x, g x ∂ν ≤ ∫ x, (1 + Real.exp c * Cᶜ.indicator (fun _ => (1:ℝ)) x) ∂ν :=
          integral_mono hgi hi2 hgb
      _ = 1 + Real.exp c * ν.real Cᶜ := by
          rw [integral_add (integrable_const _) ((integrable_const (1:ℝ)).indicator hC.compl |>.const_mul _),
            integral_const_mul, integral_indicator_const _ hC.compl]
          simp
      _ ≤ 1 + Real.exp c * Real.exp (-c) := by gcongr
      _ = 2 := by rw [← Real.exp_add]; simp; norm_num
  have hprod : ∫ σ, ∏ i, g (σ i) ∂(P ν n) ≤ 2 ^ n := by
    have := integral_fintype_prod_eq_pow (ι := Fin n) g (μ := ν)
    rw [Fintype.card_fin] at this
    rw [this]
    exact pow_le_pow_left₀ (integral_nonneg fun x => (Real.exp_pos _).le) hint n
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have hMk := mul_meas_ge_le_integral_of_nonneg (μ := P ν n)
    (Filter.Eventually.of_forall fun σ => (Finset.prod_pos fun i _ => Real.exp_pos _).le)
    (Integrable.fintype_prod (f := fun _ x => g x) (fun _ => hgi)) (Real.exp (c * n / M))
  have hsub : {σ : Fin n → E | (n:ℝ) / M ≤ cnt C σ} ⊆
      {σ | Real.exp (c * n / M) ≤ ∏ i, g (σ i)} := by
    intro σ hσ
    simp only [Set.mem_setOf_eq] at *
    rw [hg]; simp only
    rw [← Real.exp_sum, ← Finset.mul_sum]
    apply Real.exp_le_exp.2
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hσ hc
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact hMk.trans hprod

end Tight

section Tight2
variable (ν : Measure E) [IsProbabilityMeasure ν]

lemma exp_neg_one_le : Real.exp (-1) ≤ 1 / 2 := by
  have := Real.add_one_le_exp (1:ℝ)
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) (by linarith)

lemma bad_term (n m : ℕ) (hn : 0 < n) (L : ℝ) :
    2 ^ n * Real.exp (-(((m:ℝ) + 1) * (L + ((m:ℝ) + 1) + 1) * n / ((m + 1 : ℕ) : ℝ))) ≤
      Real.exp (-(n * L)) * (1 / 2) ^ (m + 1) := by
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hm1 : (0:ℝ) < (m:ℝ) + 1 := by positivity
  have e1 : ((m:ℝ) + 1) * (L + ((m:ℝ) + 1) + 1) * n / ((m + 1 : ℕ) : ℝ) = (L + ((m:ℝ) + 1) + 1) * n := by
    push_cast; field_simp
  rw [e1]
  have h2 : (2:ℝ) ^ n ≤ Real.exp n := by
    rw [← Real.exp_one_rpow, Real.rpow_natCast]
    exact pow_le_pow_left₀ (by norm_num) (by have := Real.add_one_le_exp (1:ℝ); linarith) n
  have h3 : Real.exp (-1) ^ (m + 1) ≤ (1 / 2) ^ (m + 1) :=
    pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_one_le _
  rw [← Real.exp_nat_mul] at h3
  calc 2 ^ n * Real.exp (-((L + ((m:ℝ) + 1) + 1) * n))
      ≤ Real.exp n * Real.exp (-((L + ((m:ℝ) + 1) + 1) * n)) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = Real.exp (-(n * L)) * Real.exp (-(n * ((m:ℝ) + 1))) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-(n * L)) * Real.exp (((m + 1 : ℕ) : ℝ) * (-1)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        apply Real.exp_le_exp.2; push_cast; nlinarith
    _ ≤ Real.exp (-(n * L)) * (1 / 2) ^ (m + 1) := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le

lemma half_tsum : ∑' m : ℕ, (2⁻¹ : ENNReal) ^ (m + 1) = 1 := by
  simp_rw [pow_succ]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, ENNReal.inv_mul_cancel]
  · norm_num
  · simp

lemma exp_tight (hν : ∀ᵐ x ∂ν, ‖x‖ ≤ 1) (L : ℝ) : ∃ T : Set E, IsCompact T ∧
    ∀ n : ℕ, 0 < n → (P ν n).real {σ | avg σ ∉ T} ≤ Real.exp (-(n * L)) := by
  classical
  set c : ℕ → ℝ := fun m => ((m:ℝ) + 1) * (L + ((m:ℝ) + 1) + 1) with hcdef
  -- WLOG L ≥ 0 handled by using max L 0 in c; here we simply require c ≥ 0 when needed
  have hK : ∀ m : ℕ, ∃ K : Set E, IsCompact (closure K) ∧
      ν Kᶜ < ENNReal.ofReal (Real.exp (-(max (c m) 0))) := fun m =>
    exists_isCompact_closure_measure_compl_lt ν _ (ENNReal.ofReal_pos.2 (Real.exp_pos _))
  choose K hKc hKm using hK
  set C : ℕ → Set E := fun m => closure (K m) with hCdef
  have hCmeas : ∀ m, MeasurableSet (C m) := fun m => isClosed_closure.measurableSet
  have hCp : ∀ m, ν.real (C m)ᶜ ≤ Real.exp (-(max (c m) 0)) := by
    intro m
    have h1 : ν (C m)ᶜ ≤ ν (K m)ᶜ := measure_mono (Set.compl_subset_compl.2 subset_closure)
    have h2 : ν (C m)ᶜ ≤ ENNReal.ofReal (Real.exp (-(max (c m) 0))) := h1.trans (hKm m).le
    rw [Measure.real]
    exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le h2
  set H : ℕ → Set E := fun m => convexHull ℝ (insert 0 (C m)) with hHdef
  have hHtb : ∀ m, TotallyBounded (H m) := fun m =>
    totallyBounded_convexHull.2 ((hKc m).insert 0).totallyBounded
  have h0H : ∀ m, (0:E) ∈ H m := fun m => subset_convexHull ℝ _ (Set.mem_insert _ _)
  set T : Set E := {z | ‖z‖ ≤ 1} ∩ ⋂ m : ℕ, {z | Metric.infDist z (H m) ≤ 1 / ((m:ℝ) + 1)} with hTdef
  have hTc : IsClosed T :=
    (isClosed_le continuous_norm continuous_const).inter
      (isClosed_iInter fun m => isClosed_le (Metric.continuous_infDist_pt _) continuous_const)
  have hTtb : TotallyBounded T := by
    apply tb_of_approx T H hHtb (fun m => ⟨0, h0H m⟩)
    intro z hz m
    exact Set.mem_iInter.1 hz.2 m
  refine ⟨T, hTtb.isCompact_of_isClosed hTc, fun n hn => ?_⟩
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  -- the good event
  set Bad : ℕ → Set (Fin n → E) := fun m => {σ | (n:ℝ) / ((m + 1 : ℕ) : ℝ) ≤ cnt (C m) σ} with hBad
  have hsub : {σ : Fin n → E | avg σ ∉ T} ⊆ {σ | ¬ ∀ i, ‖σ i‖ ≤ 1} ∪ ⋃ m, Bad m := by
    intro σ hσ
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_not, Set.mem_iUnion, not_or, not_exists, hBad,
      not_le] at hc
    obtain ⟨hb, hcnt⟩ := hc
    apply hσ
    refine ⟨avg_norm n σ hb, Set.mem_iInter.2 fun m => ?_⟩
    simp only [Set.mem_setOf_eq]
    set h := ∑ i, ((n:ℝ)⁻¹) • (if σ i ∈ C m then σ i else 0) with hh
    have hhH : h ∈ H m := by
      apply (convex_convexHull ℝ _).sum_mem (fun i _ => inv_nonneg.2 hnR.le)
      · simp [Finset.card_univ, hnR.ne']
      · intro i _
        apply subset_convexHull ℝ
        by_cases hi : σ i ∈ C m
        · rw [if_pos hi]; exact Set.mem_insert_of_mem _ hi
        · rw [if_neg hi]; exact Set.mem_insert _ _
    have hdiff : avg σ - h = ∑ i, ((n:ℝ)⁻¹) • (if σ i ∈ C m then 0 else σ i) := by
      rw [hh, avg, Finset.smul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : σ i ∈ C m <;> simp [hi]
    have hnorm : ‖avg σ - h‖ ≤ cnt (C m) σ / n := by
      rw [hdiff, cnt, Finset.sum_div]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
      by_cases hi : σ i ∈ C m
      · have : σ i ∉ (C m)ᶜ := fun h' => h' hi
        simp [hi, Set.indicator_of_notMem this]
      · have : σ i ∈ (C m)ᶜ := hi
        rw [if_neg hi, Set.indicator_of_mem this, inv_mul_eq_div]
        exact div_le_div_of_nonneg_right (hb i) hnR.le
    have hc' := hcnt m
    have hlt : cnt (C m) σ / n < 1 / ((m:ℝ) + 1) := by
      rw [div_lt_iff₀ hnR]
      push_cast at hc'
      have : 1 / ((m:ℝ) + 1) * n = n / ((m:ℝ) + 1) := by ring
      rw [this]; exact hc'
    calc Metric.infDist (avg σ) (H m) ≤ dist (avg σ) h := Metric.infDist_le_dist_of_mem hhH
      _ = ‖avg σ - h‖ := dist_eq_norm _ _
      _ ≤ 1 / ((m:ℝ) + 1) := hnorm.trans hlt.le
  -- measure bound
  have hnull : (P ν n) {σ | ¬ ∀ i, ‖σ i‖ ≤ 1} = 0 := by
    have := ae_all ν hν n
    rw [ae_iff] at this; exact this
  have hBm : ∀ m, (P ν n) (Bad m) ≤ ENNReal.ofReal (Real.exp (-(n * L))) * 2⁻¹ ^ (m + 1) := by
    intro m
    have h1 := count_bound ν (C m) (hCmeas m) (max (c m) 0) (le_max_right _ _) (hCp m) n (m+1) (Nat.succ_pos m)
    have h2 : 2 ^ n * Real.exp (-(max (c m) 0 * n / ((m + 1 : ℕ) : ℝ))) ≤
        Real.exp (-(n * L)) * (1 / 2) ^ (m + 1) := by
      refine le_trans ?_ (bad_term n m hn L)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.2
      apply neg_le_neg
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hnR.le
    have h3 := h1.trans h2
    rw [← ENNReal.ofReal_toReal (measure_ne_top (P ν n) (Bad m))]
    calc ENNReal.ofReal ((P ν n) (Bad m)).toReal ≤ ENNReal.ofReal (Real.exp (-(n * L)) * (1 / 2) ^ (m + 1)) :=
          ENNReal.ofReal_le_ofReal h3
      _ = ENNReal.ofReal (Real.exp (-(n * L))) * 2⁻¹ ^ (m + 1) := by
          rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_pow (by norm_num), one_div,
            ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have hmeas : (P ν n) {σ | avg σ ∉ T} ≤ ENNReal.ofReal (Real.exp (-(n * L))) := by
    calc (P ν n) {σ | avg σ ∉ T} ≤ (P ν n) ({σ | ¬ ∀ i, ‖σ i‖ ≤ 1} ∪ ⋃ m, Bad m) := measure_mono hsub
      _ ≤ (P ν n) {σ | ¬ ∀ i, ‖σ i‖ ≤ 1} + (P ν n) (⋃ m, Bad m) := measure_union_le _ _
      _ ≤ 0 + ∑' m, (P ν n) (Bad m) := by rw [hnull]; gcongr; exact measure_iUnion_le _
      _ ≤ 0 + ∑' m : ℕ, ENNReal.ofReal (Real.exp (-(n * L))) * 2⁻¹ ^ (m + 1) := by gcongr with m; exact hBm m
      _ = ENNReal.ofReal (Real.exp (-(n * L))) := by rw [zero_add, ENNReal.tsum_mul_left, half_tsum, mul_one]
  rw [Measure.real]
  exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hmeas

end Tight2

section Closed
variable (ν : Measure E) [IsProbabilityMeasure ν]

lemma closed_bound (hν : ∀ᵐ x ∂ν, ‖x‖ ≤ 1) (F : Set E) (hF : IsClosed F) (α : ℝ)
    (hα : ∀ y ∈ F, (α : EReal) < Irate ν y) :
    ∃ N : ℕ, ∀ n : ℕ, 0 < n → (P ν n).real {σ | avg σ ∈ F} ≤ (N + 1) * Real.exp (-(n * α)) := by
  obtain ⟨T, hT, hTb⟩ := exp_tight ν hν α
  obtain ⟨N, hN⟩ := compact_bound ν hν (F ∩ T) (hT.inter_left hF) α (fun y hy => hα y hy.1)
  refine ⟨N, fun n hn => ?_⟩
  have hsub : {σ : Fin n → E | avg σ ∈ F} ⊆ {σ | avg σ ∈ F ∩ T} ∪ {σ | avg σ ∉ T} := by
    intro σ hσ
    by_cases h : avg σ ∈ T
    · exact Or.inl ⟨hσ, h⟩
    · exact Or.inr h
  calc (P ν n).real {σ | avg σ ∈ F} ≤ (P ν n).real ({σ | avg σ ∈ F ∩ T} ∪ {σ | avg σ ∉ T}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ (P ν n).real {σ | avg σ ∈ F ∩ T} + (P ν n).real {σ | avg σ ∉ T} := measureReal_union_le _ _
    _ ≤ N * Real.exp (-(n * α)) + Real.exp (-(n * α)) := add_le_add (hN n hn) (hTb n hn)
    _ = (N + 1) * Real.exp (-(n * α)) := by ring

end Closed

section Min
variable (ν : Measure E) [IsProbabilityMeasure ν]

def phi (x : E) (δ : ℝ) (g : E) : ℝ := Lam ν g - inner ℝ g x + δ / 2 * ‖g‖ ^ 2

lemma phi_lb (hν : ∀ᵐ x ∂ν, ‖x‖ ≤ 1) (x : E) (δ : ℝ) (hδ : 0 < δ) (g : E) :
    -((1 + ‖x‖) ^ 2 / (2 * δ)) ≤ phi ν x δ g := by
  unfold phi
  have h1 := Lam_ge ν hν g
  have h2 : inner ℝ g x ≤ ‖g‖ * ‖x‖ := real_inner_le_norm g x
  have h3 : 0 ≤ (δ * ‖g‖ - (1 + ‖x‖)) ^ 2 := sq_nonneg _
  have h4 : -((1 + ‖x‖) ^ 2 / (2 * δ)) = -((1 + ‖x‖) ^ 2) / (2 * δ) := by ring
  rw [h4, div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg g, norm_nonneg x]

lemma phi_mid (hν : ∀ᵐ x ∂ν, ‖x‖ ≤ 1) (x : E) (δ : ℝ) (f g : E) :
    phi ν x δ ((1/2 : ℝ) • (f + g)) ≤ (phi ν x δ f + phi ν x δ g) / 2 - δ / 8 * ‖f - g‖ ^ 2 := by
  unfold phi
  have h1 := Lam_mid ν hν f g
  have h2 : inner ℝ ((1/2 : ℝ) • (f + g)) x = (inner ℝ f x + inner ℝ g x) / 2 := by
    rw [real_inner_smul_left, inner_add_left]; ring
  have h3 : ‖(1/2 : ℝ) • (f + g)‖ ^ 2 = (‖f‖ ^ 2 + ‖g‖ ^ 2) / 2 - ‖f - g‖ ^ 2 / 4 := by
    rw [norm_smul, mul_pow, norm_add_sq_real, norm_sub_sq_real]
    norm_num; ring
  rw [h2, h3]
  nlinarith

lemma phi_cont (hν : ∀ᵐ x ∂ν, ‖x‖ ≤ 1) (x : E) (δ : ℝ) : Continuous (phi ν x δ) := by
  unfold phi
  exact ((Lam_cont ν hν).sub (continuous_id.inner continuous_const)).add
    (continuous_const.mul (continuous_norm.pow 2))

lemma exists_min (hν : ∀ᵐ x ∂ν, ‖x‖ ≤ 1) (x : E) (δ : ℝ) (hδ : 0 < δ) :
    ∃ f : E, ∀ g : E, phi ν x δ f ≤ phi ν x δ g := by
  set φ := phi ν x δ with hφ
  have hbdd : BddBelow (Set.range φ) := by
    refine ⟨-((1 + ‖x‖) ^ 2 / (2 * δ)), ?_⟩
    rintro _ ⟨g, rfl⟩
    exact phi_lb ν hν x δ hδ g
  set μ0 := ⨅ g, φ g with hμ0
  have hseq : ∀ k : ℕ, ∃ g : E, φ g < μ0 + 1 / ((k:ℝ) + 1) := fun k =>
    exists_lt_of_ciInf_lt (by have : (0:ℝ) < 1 / ((k:ℝ) + 1) := by positivity
                              linarith)
  choose s hs using hseq
  have hle : ∀ g, μ0 ≤ φ g := fun g => ciInf_le hbdd g
  have hcauchy : CauchySeq s := by
    refine cauchySeq_of_le_tendsto_0 (fun N : ℕ => Real.sqrt (8 / (δ * ((N:ℝ) + 1)))) ?_ ?_
    · intro a b N ha hb
      have hm := phi_mid ν hν x δ (s a) (s b)
      have hmid := hle ((1/2 : ℝ) • (s a + s b))
      have ha' : 1 / ((a:ℝ) + 1) ≤ 1 / ((N:ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right ha 1)
      have hb' : 1 / ((b:ℝ) + 1) ≤ 1 / ((N:ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hb 1)
      have hsa := hs a
      have hsb := hs b
      have hd : δ / 8 * ‖s a - s b‖ ^ 2 ≤ 1 / ((N:ℝ) + 1) := by linarith
      rw [dist_eq_norm]
      apply Real.le_sqrt_of_sq_le
      rw [le_div_iff₀ (by positivity)]
      have : 1 / ((N:ℝ) + 1) * ((N:ℝ) + 1) = 1 := by field_simp
      nlinarith [norm_nonneg (s a - s b)]
    · have : Tendsto (fun N : ℕ => 8 / (δ * ((N:ℝ) + 1))) atTop (𝓝 0) := by
        have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        have := h.const_mul (8 / δ)
        rw [mul_zero] at this
        refine this.congr fun N => ?_
        field_simp
      have := (Real.continuous_sqrt.tendsto 0).comp this
      rwa [Real.sqrt_zero] at this
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨f, fun g => ?_⟩
  have h1 : Tendsto (fun k => φ (s k)) atTop (𝓝 (φ f)) := ((phi_cont ν hν x δ).tendsto f).comp hf
  have h2 : Tendsto (fun k : ℕ => μ0 + 1 / ((k:ℝ) + 1)) atTop (𝓝 μ0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add μ0
    rwa [add_zero] at this
  have h3 : φ f ≤ μ0 := le_of_tendsto_of_tendsto' h1 h2 fun k => (hs k).le
  exact h3.trans (hle g)

end Min

section Grad
variable (ν : Measure E) [IsProbabilityMeasure ν]

lemma inner_line (f g y : E) (t : ℝ) : inner ℝ (f + t • g) y = inner ℝ f y + t * inner ℝ g y := by
  rw [inner_add_left, real_inner_smul_left]

lemma hasDeriv_Z (hν : ∀ᵐ x ∂ν, ‖x‖ ≤ 1) (f g : E) :
    HasDerivAt (fun t : ℝ => Zf ν (f + t • g)) (∫ y, inner ℝ g y * Real.exp (inner ℝ f y) ∂ν) 0 := by
  unfold Zf
  have hmeasF : ∀ t : ℝ, AEStronglyMeasurable (fun y => Real.exp (inner ℝ (f + t • g) y)) ν :=
    fun t => (meas_exp (f + t • g)).aestronglyMeasurable
  have hmeasF' : AEStronglyMeasurable (fun y => inner ℝ g y * Real.exp (inner ℝ (f + (0:ℝ) • g) y)) ν :=
    (((continuous_const.inner continuous_id).measurable).mul (meas_exp _)).aestronglyMeasurable
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (x₀ := (0:ℝ))
    (F := fun t y => Real.exp (inner ℝ (f + t • g) y))
    (F' := fun t y => inner ℝ g y * Real.exp (inner ℝ (f + t • g) y))
    (bound := fun _ => ‖g‖ * Real.exp (‖f‖ + ‖g‖)) (Metric.ball_mem_nhds 0 one_pos)
    (Filter.Eventually.of_forall hmeasF) (int_exp ν hν _) hmeasF' ?_ (integrable_const _) ?_
  · have e : ∫ y, inner ℝ g y * Real.exp (inner ℝ (f + (0:ℝ) • g) y) ∂ν =
        ∫ y, inner ℝ g y * Real.exp (inner ℝ f y) ∂ν := by simp
    rw [← e]; exact h.2
  · filter_upwards [hν] with y hy
    intro t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), inner_line]
    have hg := inner_bound g y hy
    have hf := inner_bound f y hy
    apply mul_le_mul hg _ (Real.exp_pos _).le (norm_nonneg _)
    apply Real.exp_le_exp.2
    have : t * inner ℝ g y ≤ ‖g‖ := by
      calc t * inner ℝ g y ≤ |t * inner ℝ g y| := le_abs_self _
        _ = |t| * |inner ℝ g y| := abs_mul _ _
        _ ≤ 1 * ‖g‖ := mul_le_mul ht.le hg (abs_nonneg _) zero_le_one
        _ = ‖g‖ := one_mul _
    linarith [(le_abs_self (inner ℝ f y)).trans hf]
  · filter_upwards with y
    intro t _
    have e : (fun t : ℝ => Real.exp (inner ℝ (f + t • g) y)) =
        fun t => Real.exp (inner ℝ f y + t * inner ℝ g y) := by
      funext t; rw [inner_line]
    show HasDerivAt (fun t : ℝ => Real.exp (inner ℝ (f + t • g) y)) _ t
    rw [e, inner_line]
    have := (((hasDerivAt_id' t).mul_const (inner ℝ g y)).const_add (inner ℝ f y)).exp
    convert this using 1
    ring

lemma grad_cond (hν : ∀ᵐ x ∂ν, ‖x‖ ≤ 1) (x : E) (δ : ℝ) (f : E)
    (hmin : ∀ g, phi ν x δ f ≤ phi ν x δ g) (g : E) :
    ∫ y, inner ℝ g y * Real.exp (inner ℝ f y) ∂ν = Zf ν f * inner ℝ g (x - δ • f) := by
  set D := ∫ y, inner ℝ g y * Real.exp (inner ℝ f y) ∂ν with hD
  set ψ : ℝ → ℝ := fun t => phi ν x δ (f + t • g) with hψ
  have hψe : ψ = fun t => Real.log (Zf ν (f + t • g)) +
      ((-(inner ℝ f x) + δ / 2 * ‖f‖ ^ 2) + (-(inner ℝ g x) + δ * inner ℝ f g) * t +
        (δ / 2 * ‖g‖ ^ 2) * t ^ 2) := by
    funext t
    simp only [hψ, phi, Lam]
    rw [inner_line, norm_add_sq_real, norm_smul, real_inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have hlog : HasDerivAt (fun t : ℝ => Real.log (Zf ν (f + t • g))) (D / Zf ν f) 0 := by
    have h1 := (hasDeriv_Z ν hν f g).log (by simpa using (Zf_pos ν hν f).ne')
    simpa using h1
  have hq : HasDerivAt (fun t : ℝ => (-(inner ℝ f x) + δ / 2 * ‖f‖ ^ 2) +
      (-(inner ℝ g x) + δ * inner ℝ f g) * t + (δ / 2 * ‖g‖ ^ 2) * t ^ 2)
      (-(inner ℝ g x) + δ * inner ℝ f g) 0 := by
    have := ((hasDerivAt_const (0:ℝ) (-(inner ℝ f x) + δ / 2 * ‖f‖ ^ 2)).add
      ((hasDerivAt_id' (0:ℝ)).const_mul (-(inner ℝ g x) + δ * inner ℝ f g))).add
      ((hasDerivAt_pow 2 (0:ℝ)).const_mul (δ / 2 * ‖g‖ ^ 2))
    exact this.congr_deriv (by norm_num)
  have hder : HasDerivAt ψ (D / Zf ν f + (-(inner ℝ g x) + δ * inner ℝ f g)) 0 := by
    rw [hψe]; exact hlog.add hq
  have hmin' : IsLocalMin ψ 0 := by
    apply Filter.Eventually.of_forall
    intro t
    simp only [hψ, zero_smul, add_zero]
    exact hmin _
  have h0 := hmin'.hasDerivAt_eq_zero hder
  have hZ := (Zf_pos ν hν f).ne'
  rw [inner_sub_right, real_inner_smul_right, real_inner_comm f g]
  field_simp at h0
  linarith

lemma int_tilt (hν : ∀ᵐ x ∂ν, ‖x‖ ≤ 1) (f x' : E) :
    Integrable (fun y => Real.exp (inner ℝ f y) • (y - x')) ν := by
  have hm : Measurable fun y : E => y - x' := measurable_id.sub_const x'
  refine Integrable.of_bound ((meas_exp f).smul hm).aestronglyMeasurable
    (Real.exp ‖f‖ * (1 + ‖x'‖)) ?_
  filter_upwards [hν] with y hy
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul (exp_le f y hy) ((norm_sub_le y x').trans (by linarith)) (norm_nonneg _)
    (Real.exp_pos _).le

lemma tilt_mean (hν : ∀ᵐ x ∂ν, ‖x‖ ≤ 1) (f x' : E)
    (hD : ∀ g, ∫ y, inner ℝ g y * Real.exp (inner ℝ f y) ∂ν = Zf ν f * inner ℝ g x') :
    ∫ y, Real.exp (inner ℝ f y) • (y - x') ∂ν = 0 := by
  set v := ∫ y, Real.exp (inner ℝ f y) • (y - x') ∂ν with hv
  have h1 := integral_inner (𝕜 := ℝ) (int_tilt ν hν f x') v
  rw [← hv] at h1
  have h2 : ∫ y, inner ℝ v (Real.exp (inner ℝ f y) • (y - x')) ∂ν =
      ∫ y, (inner ℝ v y * Real.exp (inner ℝ f y) - inner ℝ v x' * Real.exp (inner ℝ f y)) ∂ν := by
    congr 1; funext y
    rw [real_inner_smul_right, inner_sub_right]; ring
  have hi1 : Integrable (fun y => inner ℝ v y * Real.exp (inner ℝ f y)) ν := by
    refine Integrable.of_bound (((continuous_const.inner continuous_id).measurable).mul
      (meas_exp f)).aestronglyMeasurable (‖v‖ * Real.exp ‖f‖) ?_
    filter_upwards [hν] with y hy
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (inner_bound v y hy) (exp_le f y hy) (Real.exp_pos _).le (norm_nonneg _)
  rw [h2, integral_sub hi1 ((int_exp ν hν f).const_mul _), integral_const_mul, hD v] at h1
  have h3 : inner ℝ v v = 0 := by rw [← h1]; unfold Zf; ring
  exact inner_self_eq_zero.1 h3

end Grad

section Moment
variable (ν : Measure E) [IsProbabilityMeasure ν]

lemma pfs_apply (n : ℕ) (σ : Fin (n+1) → E) :
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => E) (Fin.last n) σ =
      (σ (Fin.last n), fun j => σ (Fin.castSucc j)) := by
  simp [MeasurableEquiv.piFinSuccAbove]; rfl

lemma meas_mom (w : E → ℝ) (hwm : Measurable w) (a : E → E) (ham : Measurable a) (n : ℕ) :
    Measurable (fun σ : Fin n → E => ‖∑ i, a (σ i)‖ ^ 2 * ∏ i, w (σ i)) := by
  apply Measurable.mul
  · exact ((Finset.measurable_sum (f := fun i (σ : Fin n → E) => a (σ i)) _
      (fun i _ => ham.comp (measurable_pi_apply i))).norm).pow_const 2
  · exact Finset.measurable_prod (f := fun i (σ : Fin n → E) => w (σ i)) _
      (fun i _ => hwm.comp (measurable_pi_apply i))

lemma bound_mom (w : E → ℝ) (hw0 : ∀ y, 0 ≤ w y) (B : ℝ) (hwB : ∀ y, ‖y‖ ≤ 1 → w y ≤ B)
    (a : E → E) (R : ℝ) (haR : ∀ y, ‖y‖ ≤ 1 → ‖a y‖ ≤ R) (n : ℕ) (σ : Fin n → E)
    (hσ : ∀ i, ‖σ i‖ ≤ 1) :
    ‖‖∑ i, a (σ i)‖ ^ 2 * ∏ i, w (σ i)‖ ≤ (n * R) ^ 2 * B ^ n := by
  have hS : ‖∑ i, a (σ i)‖ ≤ n * R := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i, ‖a (σ i)‖ ≤ ∑ _i : Fin n, R := Finset.sum_le_sum fun i _ => haR _ (hσ i)
      _ = n * R := by simp
  have hW0 : 0 ≤ ∏ i, w (σ i) := Finset.prod_nonneg fun i _ => hw0 _
  have hW : ∏ i, w (σ i) ≤ B ^ n := by
    calc ∏ i, w (σ i) ≤ ∏ _i : Fin n, B :=
          Finset.prod_le_prod (fun i _ => hw0 _) (fun i _ => hwB _ (hσ i))
      _ = B ^ n := by simp
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hW0)]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hS 2) hW hW0 (sq_nonneg _)

lemma int_mom (hν : ∀ᵐ x ∂ν, ‖x‖ ≤ 1) (w : E → ℝ) (hwm : Measurable w) (hw0 : ∀ y, 0 ≤ w y) (B : ℝ)
    (hwB : ∀ y, ‖y‖ ≤ 1 → w y ≤ B) (a : E → E) (ham : Measurable a) (R : ℝ)
    (haR : ∀ y, ‖y‖ ≤ 1 → ‖a y‖ ≤ R) (n : ℕ) :
    Integrable (fun σ : Fin n → E => ‖∑ i, a (σ i)‖ ^ 2 * ∏ i, w (σ i)) (P ν n) := by
  refine Integrable.of_bound (meas_mom w hwm a ham n).aestronglyMeasurable ((n * R) ^ 2 * B ^ n) ?_
  filter_upwards [ae_all ν hν n] with σ hσ
  exact bound_mom w hw0 B hwB a R haR n σ hσ

lemma second_moment (hν : ∀ᵐ x ∂ν, ‖x‖ ≤ 1) (w : E → ℝ) (hwm : Measurable w) (hw0 : ∀ y, 0 ≤ w y)
    (B : ℝ) (hwB : ∀ y, ‖y‖ ≤ 1 → w y ≤ B) (a : E → E) (ham : Measurable a) (R : ℝ)
    (haR : ∀ y, ‖y‖ ≤ 1 → ‖a y‖ ≤ R) (h0 : ∫ y, w y • a y ∂ν = 0) (n : ℕ) :
    ∫ σ, ‖∑ i, a (σ i)‖ ^ 2 * ∏ i, w (σ i) ∂(P ν n) =
      n * (∫ y, w y ∂ν) ^ (n - 1) * ∫ y, ‖a y‖ ^ 2 * w y ∂ν := by
  set Z := ∫ y, w y ∂ν with hZ
  set c := ∫ y, ‖a y‖ ^ 2 * w y ∂ν with hc
  have hwi : Integrable w ν := by
    refine Integrable.of_bound hwm.aestronglyMeasurable B ?_
    filter_upwards [hν] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (hw0 y)]; exact hwB y hy
  have hwai : Integrable (fun y => w y • a y) ν := by
    refine Integrable.of_bound (hwm.smul ham).aestronglyMeasurable (B * R) ?_
    filter_upwards [hν] with y hy
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw0 y)]
    exact mul_le_mul (hwB y hy) (haR y hy) (norm_nonneg _) ((hw0 y).trans (hwB y hy))
  have hci : Integrable (fun y => ‖a y‖ ^ 2 * w y) ν := by
    refine Integrable.of_bound ((ham.norm.pow_const 2).mul hwm).aestronglyMeasurable (R ^ 2 * B) ?_
    filter_upwards [hν] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hw0 y))]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (haR y hy) 2) (hwB y hy) (hw0 y)
      (sq_nonneg _)
  induction n with
  | zero => simp
  | succ n ih =>
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => E) (Fin.last n) with he
    have hmp : MeasurePreserving e (P ν (n+1)) (ν.prod (P ν n)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => ν) (Fin.last n)
    set g : E × (Fin n → E) → ℝ := fun p =>
      ‖∑ j, a (p.2 j) + a p.1‖ ^ 2 * ((∏ j, w (p.2 j)) * w p.1) with hg
    have hge : (fun σ : Fin (n+1) → E => ‖∑ i, a (σ i)‖ ^ 2 * ∏ i, w (σ i)) = g ∘ e := by
      funext σ
      simp only [Function.comp, hg, he, pfs_apply, Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    have hgi : Integrable g (ν.prod (P ν n)) := by
      rw [← hmp.integrable_comp_emb e.measurableEmbedding, ← hge]
      exact int_mom ν hν w hwm hw0 B hwB a ham R haR (n+1)
    have hI : integral (P ν (n+1)) (g ∘ e) = ∫ p, g p ∂(ν.prod (P ν n)) :=
      hmp.integral_comp e.measurableEmbedding g
    rw [hge, hI, integral_prod_symm g hgi]
    -- inner integral
    have hinner : ∀ τ : Fin n → E, ∫ x, g (x, τ) ∂ν =
        (∏ j, w (τ j)) * (‖∑ j, a (τ j)‖ ^ 2 * Z + c) := by
      intro τ
      set S := ∑ j, a (τ j)
      set W := ∏ j, w (τ j)
      have hpt : ∀ x, g (x, τ) = W * (‖S‖ ^ 2 * w x + 2 * (w x * inner ℝ S (a x)) + ‖a x‖ ^ 2 * w x) := by
        intro x
        simp only [hg]
        rw [norm_add_sq_real]; ring
      simp_rw [hpt]
      have hi1 : Integrable (fun x => ‖S‖ ^ 2 * w x) ν := hwi.const_mul _
      have hi2 : Integrable (fun x => 2 * (w x * inner ℝ S (a x))) ν := by
        have : Integrable (fun x => inner ℝ S (w x • a x)) ν := hwai.const_inner S
        refine (this.const_mul 2).congr (Filter.Eventually.of_forall fun x => ?_)
        simp only [real_inner_smul_right]
      have e1 : ∫ x, (‖S‖ ^ 2 * w x + 2 * (w x * inner ℝ S (a x)) + ‖a x‖ ^ 2 * w x) ∂ν =
          ∫ x, (‖S‖ ^ 2 * w x + 2 * (w x * inner ℝ S (a x))) ∂ν + c := integral_add (hi1.add hi2) hci
      have e2 : ∫ x, (‖S‖ ^ 2 * w x + 2 * (w x * inner ℝ S (a x))) ∂ν =
          ∫ x, ‖S‖ ^ 2 * w x ∂ν + ∫ x, 2 * (w x * inner ℝ S (a x)) ∂ν := integral_add hi1 hi2
      rw [integral_const_mul, e1, e2, integral_const_mul, integral_const_mul]
      have hz : ∫ x, w x * inner ℝ S (a x) ∂ν = 0 := by
        have := integral_inner (𝕜 := ℝ) hwai S
        rw [h0, inner_zero_right] at this
        rw [← this]
        congr 1; funext x; rw [real_inner_smul_right]
      rw [hz]; ring
    simp_rw [hinner]
    have hWi : Integrable (fun τ : Fin n → E => ∏ j, w (τ j)) (P ν n) :=
      Integrable.fintype_prod (f := fun _ x => w x) (fun _ => hwi)
    have hMi := int_mom ν hν w hwm hw0 B hwB a ham R haR n
    have e1 : (fun τ : Fin n → E => (∏ j, w (τ j)) * (‖∑ j, a (τ j)‖ ^ 2 * Z + c)) =
        fun τ => Z * (‖∑ j, a (τ j)‖ ^ 2 * ∏ j, w (τ j)) + c * ∏ j, w (τ j) := by
      funext τ; ring
    rw [e1, integral_add (hMi.const_mul Z) (hWi.const_mul c), integral_const_mul, integral_const_mul, ih]
    have hW : ∫ τ, ∏ j, w (τ j) ∂(P ν n) = Z ^ n := by
      have := integral_fintype_prod_eq_pow (ι := Fin n) w (μ := ν)
      rw [Fintype.card_fin] at this; exact this
    rw [hW]
    rcases n with _ | k
    · simp
    · push_cast
      ring

end Moment

section BallLower
variable (ν : Measure E) [IsProbabilityMeasure ν]

lemma avg_sub (n : ℕ) (hn : 0 < n) (σ : Fin n → E) (x' : E) :
    avg σ - x' = (n : ℝ)⁻¹ • ∑ i, (σ i - x') := by
  unfold avg
  rw [Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hn.ne'), one_smul]

lemma ball_lower (hν : ∀ᵐ x ∂ν, ‖x‖ ≤ 1) (f x' : E)
    (h0 : ∫ y, Real.exp (inner ℝ f y) • (y - x') ∂ν = 0) (ε : ℝ) (hε : 0 < ε) (n : ℕ) (hn : 0 < n)
    (hnε : 2 * (1 + ‖x'‖) ^ 2 ≤ n * ε ^ 2) :
    1 / 2 * Real.exp (-(n * (inner ℝ f x' - Lam ν f + ‖f‖ * ε))) ≤
      (P ν n).real {σ | ‖avg σ - x'‖ < ε} := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  set W : (Fin n → E) → ℝ := fun σ => ∏ i, Real.exp (inner ℝ f (σ i)) with hW
  set B := {σ : Fin n → E | ‖avg σ - x'‖ < ε} with hB
  have hBm : MeasurableSet B :=
    measurableSet_lt ((meas_avg n).sub_const x').norm measurable_const
  have hWi : Integrable W (P ν n) := int_prod ν hν n f
  set Z := Zf ν f with hZ
  have hZpos : 0 < Z := Zf_pos ν hν f
  have hWint : ∫ σ, W σ ∂(P ν n) = Z ^ n := prod_formula ν n f
  have hWexp : ∀ σ, W σ = Real.exp (n * inner ℝ f (avg σ)) := by
    intro σ; simp only [hW]; rw [prod_exp, sum_inner n hn]
  set Q := Real.exp (n * (inner ℝ f x' + ‖f‖ * ε)) with hQ
  -- (a)
  have ha : ∫ σ in B, W σ ∂(P ν n) ≤ (P ν n).real B * Q := by
    have := setIntegral_mono_on hWi.integrableOn (integrableOn_const (C := Q)) hBm (fun σ hσ => by
      rw [hWexp]
      apply Real.exp_le_exp.2
      apply mul_le_mul_of_nonneg_left _ hnR.le
      have h1 : inner ℝ f (avg σ) = inner ℝ f x' + inner ℝ f (avg σ - x') := by
        rw [inner_sub_right]; ring
      have h2 : inner ℝ f (avg σ - x') ≤ ‖f‖ * ε :=
        (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (le_of_lt hσ) (norm_nonneg _))
      linarith)
    rwa [setIntegral_const, smul_eq_mul] at this
  -- (b)
  set w : E → ℝ := fun y => Real.exp (inner ℝ f y) with hw
  set a : E → E := fun y => y - x' with ha'
  have hmom := second_moment ν hν w (meas_exp f) (fun y => (Real.exp_pos _).le) (Real.exp ‖f‖)
    (fun y hy => exp_le f y hy) a (measurable_id.sub_const x') (1 + ‖x'‖)
    (fun y hy => (norm_sub_le y x').trans (by linarith)) h0 n
  have hc : ∫ y, ‖a y‖ ^ 2 * w y ∂ν ≤ (1 + ‖x'‖) ^ 2 * Z := by
    rw [hZ, Zf, ← integral_const_mul]
    apply integral_mono_ae _ ((int_exp ν hν f).const_mul _)
    · filter_upwards [hν] with y hy
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le y x').trans (by linarith)) 2
    · refine Integrable.of_bound (((measurable_id.sub_const x').norm.pow_const 2).mul
        (meas_exp f)).aestronglyMeasurable ((1 + ‖x'‖) ^ 2 * Real.exp ‖f‖) ?_
      filter_upwards [hν] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le y x').trans (by linarith)) 2)
        (exp_le f y hy) (Real.exp_pos _).le (sq_nonneg _)
  have hMi := int_mom ν hν w (meas_exp f) (fun y => (Real.exp_pos _).le) (Real.exp ‖f‖)
    (fun y hy => exp_le f y hy) a (measurable_id.sub_const x') (1 + ‖x'‖)
    (fun y hy => (norm_sub_le y x').trans (by linarith)) n
  have hb : ∫ σ in Bᶜ, W σ ∂(P ν n) ≤ Z ^ n / 2 := by
    have hK : (0:ℝ) < n ^ 2 * ε ^ 2 := by positivity
    have h1 : ∫ σ in Bᶜ, W σ ∂(P ν n) ≤
        ∫ σ in Bᶜ, (‖∑ i, a (σ i)‖ ^ 2 * ∏ i, w (σ i)) / (n ^ 2 * ε ^ 2) ∂(P ν n) := by
      apply setIntegral_mono_on hWi.integrableOn (hMi.div_const _).integrableOn hBm.compl
      intro σ hσ
      simp only [hB, Set.mem_compl_iff, Set.mem_setOf_eq, not_lt] at hσ
      rw [le_div_iff₀ hK]
      have hs : avg σ - x' = (n : ℝ)⁻¹ • ∑ i, a (σ i) := avg_sub n hn σ x'
      have hnorm : ‖avg σ - x'‖ = (n:ℝ)⁻¹ * ‖∑ i, a (σ i)‖ := by
        rw [hs, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hnR)]
      have h2 : n * ε ≤ ‖∑ i, a (σ i)‖ := by
        rw [hnorm] at hσ
        rw [inv_mul_eq_div, le_div_iff₀ hnR] at hσ
        linarith
      have h3 : n ^ 2 * ε ^ 2 ≤ ‖∑ i, a (σ i)‖ ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h2 2
      have hW0 : 0 ≤ W σ := Finset.prod_nonneg fun i _ => (Real.exp_pos _).le
      show W σ * (n ^ 2 * ε ^ 2) ≤ ‖∑ i, a (σ i)‖ ^ 2 * W σ
      nlinarith
    have h2 : ∫ σ in Bᶜ, (‖∑ i, a (σ i)‖ ^ 2 * ∏ i, w (σ i)) / (n ^ 2 * ε ^ 2) ∂(P ν n) ≤
        ∫ σ, (‖∑ i, a (σ i)‖ ^ 2 * ∏ i, w (σ i)) / (n ^ 2 * ε ^ 2) ∂(P ν n) :=
      setIntegral_le_integral (hMi.div_const _) (Filter.Eventually.of_forall fun σ =>
        div_nonneg (mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun i _ => (Real.exp_pos _).le)) hK.le)
    have h3 : ∫ σ, (‖∑ i, a (σ i)‖ ^ 2 * ∏ i, w (σ i)) / (n ^ 2 * ε ^ 2) ∂(P ν n) ≤ Z ^ n / 2 := by
      rw [integral_div, hmom]
      rw [div_le_iff₀ hK]
      have hZn : Z ^ (n - 1) * Z = Z ^ n := pow_sub_one_mul hn.ne' Z
      have hZ0 : 0 ≤ Z ^ (n - 1) := pow_nonneg hZpos.le _
      calc (n:ℝ) * Z ^ (n - 1) * ∫ y, ‖a y‖ ^ 2 * w y ∂ν ≤ n * Z ^ (n - 1) * ((1 + ‖x'‖) ^ 2 * Z) :=
            mul_le_mul_of_nonneg_left hc (by positivity)
        _ = n * (1 + ‖x'‖) ^ 2 * Z ^ n := by rw [← hZn]; ring
        _ ≤ n * (n * ε ^ 2 / 2) * Z ^ n := by
            apply mul_le_mul_of_nonneg_right _ (pow_nonneg hZpos.le _)
            apply mul_le_mul_of_nonneg_left _ hnR.le
            linarith
        _ = Z ^ n / 2 * (n ^ 2 * ε ^ 2) := by ring
    exact h1.trans (h2.trans h3)
  have hsplit := integral_add_compl hBm hWi
  rw [hWint] at hsplit
  have hQ0 : 0 < Q := Real.exp_pos _
  have hfin : Z ^ n / 2 ≤ (P ν n).real B * Q := by linarith
  have hZn : Z ^ n = Real.exp (n * Lam ν f) := by
    rw [Real.exp_nat_mul, Lam, Real.exp_log hZpos]
  rw [hZn] at hfin
  rw [← div_le_iff₀ hQ0] at hfin
  refine le_trans (le_of_eq ?_) hfin
  rw [hQ, div_div, mul_comm 2, ← div_div, ← Real.exp_sub]
  rw [div_eq_mul_inv _ 2, mul_comm]
  congr 2
  · ring
  · ring

end BallLower

section LDP
/-- converse: from an exponential bound to a speedLog bound -/
lemma sl_of_le (s : ℝ) (hs : 0 < s) (q : ENNReal) (hq : q ≠ ⊤) (c : ℝ)
    (h : q.toReal ≤ Real.exp (s * c)) : ReflectedRWLDP.SamplePath.speedLog s q ≤ (c : EReal) := by
  rcases eq_or_ne q 0 with h0 | h0
  · rw [h0]; unfold ReflectedRWLDP.SamplePath.speedLog
    rw [ENNReal.log_zero, EReal.coe_mul_bot_of_pos (inv_pos.2 hs)]; exact bot_le
  have hpos : 0 < q.toReal := ENNReal.toReal_pos h0 hq
  unfold ReflectedRWLDP.SamplePath.speedLog
  rw [ENNReal.log_pos_real h0 hq, ← EReal.coe_mul, EReal.coe_le_coe_iff]
  have hl := Real.log_le_log hpos h
  rw [Real.log_exp] at hl
  have := mul_le_mul_of_nonneg_left hl (inv_pos.2 hs).le
  rwa [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul] at this

lemma sl_of_ge (s : ℝ) (hs : 0 < s) (q : ENNReal) (hq : q ≠ ⊤) (c : ℝ)
    (h : Real.exp (s * c) ≤ q.toReal) : (c : EReal) ≤ ReflectedRWLDP.SamplePath.speedLog s q := by
  have hpos : 0 < q.toReal := lt_of_lt_of_le (Real.exp_pos _) h
  have h0 : q ≠ 0 := fun h0 => by rw [h0] at hpos; simp at hpos
  unfold ReflectedRWLDP.SamplePath.speedLog
  rw [ENNReal.log_pos_real h0 hq, ← EReal.coe_mul, EReal.coe_le_coe_iff]
  have hl := Real.log_le_log (Real.exp_pos _) h
  rw [Real.log_exp] at hl
  have := mul_le_mul_of_nonneg_left hl (inv_pos.2 hs).le
  rwa [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul] at this



variable (ν : Measure E) [IsProbabilityMeasure ν]

lemma Irate_nonneg (x : E) : 0 ≤ Irate ν x := by
  unfold Irate
  refine le_trans (le_of_eq ?_) (le_iSup _ (0 : E))
  simp [Lam_zero]

lemma Irate_lsc : LowerSemicontinuous (Irate ν) := by
  unfold Irate
  apply lowerSemicontinuous_iSup
  intro f
  exact (continuous_coe_real_ereal.comp ((continuous_const.inner continuous_id).sub continuous_const)).lowerSemicontinuous

lemma term_le' (f x : E) : ((inner ℝ f x - Lam ν f : ℝ) : EReal) ≤ Irate ν x :=
  le_iSup (fun f : E => ((inner ℝ f x - Lam ν f : ℝ) : EReal)) f

lemma map_avg_apply (n : ℕ) (A : Set E) (hA : MeasurableSet A) :
    ((P ν n).map avg) A = (P ν n) {σ | avg σ ∈ A} := Measure.map_apply (meas_avg n) hA

lemma lower_open (hν : ∀ᵐ x ∂ν, ‖x‖ ≤ 1) (G : Set E) (hG : IsOpen G) :
    -(((⨅ ξ ∈ G, (Irate ν ξ).toENNReal : ENNReal)) : EReal) ≤
      liminf (fun k : ℕ => ReflectedRWLDP.SamplePath.speedLog ((k+1 : ℕ) : ℝ)
        (((P ν (k+1)).map avg) G)) atTop := by
  rw [← EReal.ge_of_forall_gt_iff_ge]
  intro z hz
  have h1 : (((⨅ ξ ∈ G, (Irate ν ξ).toENNReal : ENNReal)) : EReal) < -(z : EReal) := EReal.lt_neg_comm.1 hz
  have hz0 : 0 < -z := by
    have := lt_of_le_of_lt (EReal.coe_ennreal_nonneg _) h1
    rw [← EReal.coe_neg] at this; exact_mod_cast this
  have h2 : (⨅ ξ ∈ G, (Irate ν ξ).toENNReal : ENNReal) < ENNReal.ofReal (-z) := by
    rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hz0.le,
      EReal.coe_neg]
    exact h1
  obtain ⟨x, hxG, hx⟩ : ∃ x ∈ G, (Irate ν x).toENNReal < ENNReal.ofReal (-z) := by
    simpa only [iInf_lt_iff, exists_prop] using h2
  have hx' : Irate ν x < ((-z : ℝ) : EReal) := by
    have := EReal.coe_ennreal_lt_coe_ennreal_iff.2 hx
    rwa [EReal.coe_toENNReal (Irate_nonneg ν x), EReal.coe_ennreal_ofReal, max_eq_left hz0.le] at this
  have hnt : Irate ν x ≠ ⊤ := fun h => by rw [h] at hx'; exact absurd hx' (not_lt.2 le_top)
  have hnb : Irate ν x ≠ ⊥ := fun h => by
    have := Irate_nonneg ν x; rw [h] at this; exact absurd this (not_le.2 EReal.bot_lt_zero)
  have hr0' := Irate_nonneg ν x
  have hterm := fun f => term_le' ν f x
  lift Irate ν x to ℝ using ⟨hnt, hnb⟩ with r hr
  have hr0 : 0 ≤ r := by exact_mod_cast hr0'
  have hrz : r < -z := by exact_mod_cast hx'
  have hterm' : ∀ f : E, inner ℝ f x - Lam ν f ≤ r := fun f => by exact_mod_cast hterm f
  obtain ⟨ε0, hε0, hball0⟩ := Metric.isOpen_iff.1 hG x hxG
  set δ := ε0 ^ 2 / (8 * (r + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨f, hf⟩ := exists_min ν hν x δ hδ0
  have hD := grad_cond ν hν x δ f hf
  set x' := x - δ • f with hx'def
  have h0 := tilt_mean ν hν f x' hD
  have hJ : inner ℝ f x' - Lam ν f ≤ r := by
    have e : inner ℝ f x' = inner ℝ f x - δ * ‖f‖ ^ 2 := by
      rw [hx'def, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have := hterm' f
    have : 0 ≤ δ * ‖f‖ ^ 2 := by positivity
    linarith
  have hdist : ‖x' - x‖ ≤ ε0 / 2 := by
    have hphi := hf 0
    simp only [phi, Lam_zero, inner_zero_left, norm_zero] at hphi
    have h3 := hterm' f
    have h4 : δ / 2 * ‖f‖ ^ 2 ≤ r := by
      have : inner ℝ f x - Lam ν f ≥ δ / 2 * ‖f‖ ^ 2 := by nlinarith
      linarith
    have e : ‖x' - x‖ = δ * ‖f‖ := by
      rw [hx'def, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hδ0]
    rw [e]
    have h5 : (δ * ‖f‖) ^ 2 ≤ (ε0 / 2) ^ 2 := by
      have : (δ * ‖f‖) ^ 2 = δ * (δ * ‖f‖ ^ 2) := by ring
      rw [this]
      have h6 : δ * (δ * ‖f‖ ^ 2) ≤ δ * (2 * r) := mul_le_mul_of_nonneg_left (by linarith) hδ0.le
      have h7 : δ * (2 * r) ≤ (ε0 / 2) ^ 2 := by
        rw [hδ]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h5
  set gap := -z - r with hgap
  have hgap0 : 0 < gap := by linarith
  set ε := min (ε0 / 4) (gap / (2 * (‖f‖ + 1))) with hεdef
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hsub : ∀ n : ℕ, {σ : Fin n → E | ‖avg σ - x'‖ < ε} ⊆ {σ | avg σ ∈ G} := by
    intro n σ hσ
    simp only [Set.mem_setOf_eq] at hσ ⊢
    apply hball0
    rw [Metric.mem_ball, dist_eq_norm]
    have : ‖avg σ - x‖ ≤ ‖avg σ - x'‖ + ‖x' - x‖ := by
      have := norm_add_le (avg σ - x') (x' - x)
      simpa using this
    have hε4 : ε ≤ ε0 / 4 := min_le_left _ _
    linarith
  have hfε : ‖f‖ * ε ≤ gap / 2 := by
    have : ε ≤ gap / (2 * (‖f‖ + 1)) := min_le_right _ _
    calc ‖f‖ * ε ≤ ‖f‖ * (gap / (2 * (‖f‖ + 1))) := mul_le_mul_of_nonneg_left this (norm_nonneg _)
      _ ≤ (‖f‖ + 1) * (gap / (2 * (‖f‖ + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = gap / 2 := by field_simp
  obtain ⟨N, hN⟩ := exists_nat_gt (max (2 * (1 + ‖x'‖) ^ 2 / ε ^ 2) (2 * Real.log 2 / gap))
  apply Filter.le_liminf_of_le (by isBoundedDefault)
  filter_upwards [Filter.eventually_ge_atTop N] with k hk
  set n := k + 1 with hn
  have hnpos : 0 < n := Nat.succ_pos k
  have hnR : (N:ℝ) < n := by
    have : (N:ℝ) ≤ k := by exact_mod_cast hk
    push_cast [hn]; linarith
  have hn1 : 2 * (1 + ‖x'‖) ^ 2 ≤ n * ε ^ 2 := by
    have := (le_max_left _ _).trans (hN.trans hnR).le
    rwa [div_le_iff₀ (by positivity)] at this
  have hn2 : 2 * Real.log 2 / gap ≤ n := (le_max_right _ _).trans (hN.trans hnR).le
  have hbl := ball_lower ν hν f x' h0 ε hε n hnpos hn1
  have hq : (((P ν n).map avg) G).toReal ≥ (P ν n).real {σ | ‖avg σ - x'‖ < ε} := by
    rw [map_avg_apply ν n G hG.measurableSet]
    exact measureReal_mono (hsub n) (measure_ne_top _ _)
  apply sl_of_ge _ (by positivity) _ (measure_ne_top _ _) z
  refine le_trans ?_ (hbl.trans hq)
  have hlog : Real.log 2 ≤ n * gap / 2 := by
    rw [div_le_iff₀ hgap0] at hn2; linarith
  calc Real.exp (((k+1 : ℕ) : ℝ) * z) = Real.exp (n * z) := by rw [hn]
    _ ≤ 1 / 2 * Real.exp (-(n * (inner ℝ f x' - Lam ν f + ‖f‖ * ε))) := by
        rw [← Real.exp_log (show (0:ℝ) < 1/2 by norm_num), ← Real.exp_add]
        apply Real.exp_le_exp.2
        rw [one_div, Real.log_inv]
        have hnR' : (0:ℝ) ≤ n := by positivity
        have : n * (inner ℝ f x' - Lam ν f + ‖f‖ * ε) ≤ n * (r + gap / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hnR'
        have hz' : z = -r - gap := by rw [hgap]; ring
        rw [hz']
        nlinarith

lemma upper_closed (hν : ∀ᵐ x ∂ν, ‖x‖ ≤ 1) (C : Set E) (hC : IsClosed C) :
    limsup (fun k : ℕ => ReflectedRWLDP.SamplePath.speedLog ((k+1 : ℕ) : ℝ)
      (((P ν (k+1)).map avg) C)) atTop ≤ -(((⨅ ξ ∈ C, (Irate ν ξ).toENNReal : ENNReal)) : EReal) := by
  rw [← EReal.le_of_forall_lt_iff_le]
  intro z hz
  have h1 : -(z : EReal) < (((⨅ ξ ∈ C, (Irate ν ξ).toENNReal : ENNReal)) : EReal) := EReal.neg_lt_comm.1 hz
  obtain ⟨w0, hw1, hw2⟩ := EReal.lt_iff_exists_real_btwn.1 h1
  rw [← EReal.coe_neg, EReal.coe_lt_coe_iff] at hw1
  have hα : ∀ y ∈ C, (w0 : EReal) < Irate ν y := by
    intro y hy
    refine lt_of_lt_of_le hw2 ?_
    rw [← EReal.coe_toENNReal (Irate_nonneg ν y)]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.2 (iInf₂_le y hy)
  obtain ⟨N, hN⟩ := closed_bound ν hν C hC w0 hα
  have hzw : 0 < z + w0 := by linarith
  obtain ⟨M, hM⟩ := exists_nat_gt (Real.log ((N:ℝ) + 1) / (z + w0))
  apply Filter.limsup_le_of_le (by isBoundedDefault)
  filter_upwards [Filter.eventually_ge_atTop M] with k hk
  set n := k + 1 with hn
  have hnpos : 0 < n := Nat.succ_pos k
  have hnR : (M:ℝ) < n := by
    have : (M:ℝ) ≤ k := by exact_mod_cast hk
    push_cast [hn]; linarith
  apply sl_of_le _ (by positivity) _ (measure_ne_top _ _) z
  have hq : (((P ν n).map avg) C).toReal = (P ν n).real {σ | avg σ ∈ C} := by
    rw [map_avg_apply ν n C hC.measurableSet]; rfl
  show (((P ν n).map avg) C).toReal ≤ Real.exp (((k+1 : ℕ) : ℝ) * z)
  rw [hq]
  refine (hN n hnpos).trans ?_
  have hlog : Real.log ((N:ℝ) + 1) ≤ n * (z + w0) := by
    have := hM.trans hnR
    rw [div_lt_iff₀ hzw] at this; linarith
  have hc : ((k+1 : ℕ) : ℝ) = (n : ℝ) := by simp [hn]
  rw [hc, ← Real.exp_log (show (0:ℝ) < (N:ℝ) + 1 by positivity), ← Real.exp_add]
  apply Real.exp_le_exp.2
  rw [mul_add] at hlog
  linarith

end LDP

end TFIMPhaseDiagram.Classical.CRG

open TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.Supplement TFIMPhaseDiagram.Classical.CRG
  MeasureTheory Filter Topology in
theorem solution (η : ℝ) (hη : 0 < η) : HasNormLDP (averageLaw η) (cramerRate η) := by
  have : IsProbabilityMeasure (pathLaw η false) := P26M.pathLaw_prob η hη.le false
  have hP : IsProbabilityMeasure (nuL2 η) := by
    unfold nuL2; exact Measure.isProbabilityMeasure_map Supplement.P26A.pathL2_meas.aemeasurable
  have hν : ∀ᵐ x ∂(nuL2 η), ‖x‖ ≤ 1 := by
    rw [ae_iff]
    have := VT.nu_out η
    simpa only [not_le] using this
  have hI : cramerRate η = Irate (nuL2 η) := by
    funext x; rfl
  have hμ : ∀ n, averageLaw η n = (P (nuL2 η) n).map avg := fun n => rfl
  have hp : ∀ k : ℕ, IsProbabilityMeasure (averageLaw η (k+1)) := fun k => by
    rw [hμ]; exact Measure.isProbabilityMeasure_map (meas_avg (k+1)).aemeasurable
  refine ⟨hI ▸ Irate_lsc (nuL2 η), fun x => hI ▸ Irate_nonneg (nuL2 η) x, hp, ?_⟩
  letI : ∀ k : ℕ, IsProbabilityMeasure (averageLaw η (k+1)) := hp
  have hev : ∀ (A : Set CircleL2), MeasurableSet A → ∀ k : ℕ,
      (Measure.infinitePi (fun k => averageLaw η (k+1))) {ω | ω k ∈ A} = averageLaw η (k+1) A := by
    intro A hA k
    rw [← Measure.infinitePi_map_eval (fun k => averageLaw η (k+1)) k,
      Measure.map_apply (measurable_pi_apply k) hA]
    rfl
  refine ⟨fun G hG => ?_, fun C hC => ?_⟩
  · have hG' := (VT.isOpenD_iff G).1 hG
    simp only [hev G hG'.measurableSet]
    simp only [hμ, hI]
    exact lower_open (nuL2 η) hν G hG'
  · have hC' := (VT.isClosedD_iff C).1 hC
    simp only [hev C hC'.measurableSet]
    simp only [hμ, hI]
    exact upper_closed (nuL2 η) hν C hC'
