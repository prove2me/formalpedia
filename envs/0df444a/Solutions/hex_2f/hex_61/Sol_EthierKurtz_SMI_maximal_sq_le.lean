-- Prove2me | solution 1 for EthierKurtz.SMI.maximal_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T14:40:43.646993+00:00
-- url     : https://prove2.me/submissions/58bb29a8-69fa-4f53-8b27-41482c5be209

import Mathlib

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.SMI.MaximalSqLeAux

/-- partial sums -/
def S (x : ℕ → ℝ) (j : ℕ) : ℝ := ∑ k ∈ Finset.range j, x k

/-- running maximum of `0, S 1, ..., S j` -/
def M (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => max (M x j) (S x (j + 1))

def D (x : ℕ → ℝ) (k : ℕ) : ℝ := M x (k + 1) - M x k

lemma M_succ (x : ℕ → ℝ) (j : ℕ) : M x (j + 1) = max (M x j) (S x (j + 1)) := rfl

lemma M_nonneg (x : ℕ → ℝ) : ∀ j, 0 ≤ M x j
  | 0 => le_rfl
  | j + 1 => le_trans (M_nonneg x j) (le_max_left _ _)

lemma S_le_M (x : ℕ → ℝ) : ∀ j, S x j ≤ M x j
  | 0 => by simp [S, M]
  | j + 1 => le_max_right _ _

lemma M_mono (x : ℕ → ℝ) {i j : ℕ} (h : i ≤ j) : M x i ≤ M x j := by
  induction j with
  | zero => simp at h; subst h; rfl
  | succ j ih =>
    rcases Nat.of_le_succ h with h | h
    · exact le_trans (ih h) (le_max_left _ _)
    · subst h; rfl

lemma S_le_M_of_le (x : ℕ → ℝ) {i j : ℕ} (h : i ≤ j) : S x i ≤ M x j :=
  le_trans (S_le_M x i) (M_mono x h)

lemma S_succ (x : ℕ → ℝ) (j : ℕ) : S x (j + 1) = S x j + x j := by
  simp [S, Finset.sum_range_succ]

lemma D_nonneg (x : ℕ → ℝ) (k : ℕ) : 0 ≤ D x k := by
  simp only [D, M_succ]; linarith [le_max_left (M x k) (S x (k + 1))]

lemma D_le (x : ℕ → ℝ) (k : ℕ) : D x k ≤ |x k| := by
  simp only [D, M_succ]
  have h1 := S_le_M x k
  have h2 := S_succ x k
  have h3 := le_abs_self (x k)
  have h4 := abs_nonneg (x k)
  rcases le_total (M x k) (S x (k + 1)) with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

lemma step (x : ℕ → ℝ) (k : ℕ) :
    M x (k + 1) ^ 2 - M x k ^ 2 ≤ 2 * S x (k + 1) * D x k := by
  simp only [D, M_succ]
  have h0 := M_nonneg x k
  rcases le_total (M x k) (S x (k + 1)) with h | h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h]; simp

lemma sum_D (x : ℕ → ℝ) (n : ℕ) : ∑ k ∈ Finset.range n, D x k = M x n := by
  simp only [D]; rw [Finset.sum_range_sub (M x) n]; simp [M]

lemma main_ineq (x : ℕ → ℝ) (n : ℕ) :
    M x n ^ 2 ≤ 4 * S x n ^ 2 - 4 * ∑ k ∈ Finset.range n, (S x n - S x (k + 1)) * D x k := by
  have h1 : M x n ^ 2 ≤ ∑ k ∈ Finset.range n, 2 * S x (k + 1) * D x k := by
    have := Finset.sum_le_sum (fun k (_ : k ∈ Finset.range n) => step x k)
    rw [Finset.sum_range_sub (fun j => M x j ^ 2) n] at this
    simpa [M] using this
  have h2 : ∑ k ∈ Finset.range n, 2 * S x (k + 1) * D x k =
      2 * S x n * M x n - 2 * ∑ k ∈ Finset.range n, (S x n - S x (k + 1)) * D x k := by
    rw [← sum_D x n, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  nlinarith [sq_nonneg (M x n - 2 * S x n)]

lemma S_neg (x : ℕ → ℝ) (j : ℕ) : S (fun i => -x i) j = - S x j := by
  simp [S, Finset.sum_neg_distrib]

lemma sq_S_eq (x : ℕ → ℝ) (n : ℕ) :
    S x n ^ 2 = ∑ k ∈ Finset.range n, x k ^ 2 +
      2 * ∑ k ∈ Finset.range n, x k * (S x n - S x (k + 1)) := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun k => x k * _)]
    have : ∑ k ∈ Finset.range n, x k * (S x (n + 1) - S x (k + 1)) =
        ∑ k ∈ Finset.range n, x k * (S x n - S x (k + 1)) + x n * S x n := by
      rw [S_succ, show S x n = ∑ k ∈ Finset.range n, x k from rfl, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [this, S_succ]
    nlinarith [ih]

/-- the coefficient -/
def c (x : ℕ → ℝ) (k : ℕ) : ℝ := 16 * x k - 4 * D x k + 4 * D (fun i => -x i) k

lemma abs_c_le (x : ℕ → ℝ) (k : ℕ) : |c x k| ≤ 24 * |x k| := by
  have h1 := D_nonneg x k
  have h2 := D_le x k
  have h3 := D_nonneg (fun i => -x i) k
  have h4 := D_le (fun i => -x i) k
  simp only [abs_neg] at h4
  unfold c
  rw [abs_le]; constructor <;> cases abs_cases (x k) <;> linarith

lemma pointwise (x : ℕ → ℝ) (n : ℕ) :
    (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun j => (∑ k ∈ Finset.range j, x k) ^ 2) ≤
      8 * ∑ k ∈ Finset.range n, x k ^ 2 +
      ∑ k ∈ Finset.range n, (∑ j ∈ Finset.Ico (k + 1) n, x j) * c x k := by
  have hP := main_ineq x n
  have hN := main_ineq (fun i => -x i) n
  have hsq := sq_S_eq x n
  simp only [S_neg] at hN
  have hsup : (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun j => (∑ k ∈ Finset.range j, x k) ^ 2) ≤
      M x n ^ 2 + M (fun i => -x i) n ^ 2 := by
    refine Finset.sup'_le _ _ fun j hj => ?_
    have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have a1 := S_le_M_of_le x hj'
    have a2 := S_le_M_of_le (fun i => -x i) hj'
    rw [S_neg] at a2
    have a3 := M_nonneg x n
    have a4 := M_nonneg (fun i => -x i) n
    change S x j ^ 2 ≤ _
    rcases le_total 0 (S x j) with h | h
    · nlinarith
    · nlinarith
  have hIco : ∀ k ∈ Finset.range n, ∑ j ∈ Finset.Ico (k + 1) n, x j = S x n - S x (k + 1) := by
    intro k hk
    rw [Finset.sum_Ico_eq_sub _ (Finset.mem_range.mp hk)]; rfl
  have hI : ∑ k ∈ Finset.range n, (∑ j ∈ Finset.Ico (k + 1) n, x j) * c x k =
      ∑ k ∈ Finset.range n, (S x n - S x (k + 1)) * c x k :=
    Finset.sum_congr rfl fun k hk => by rw [hIco k hk]
  rw [hI]
  have e : ∑ k ∈ Finset.range n, (S x n - S x (k + 1)) * c x k =
      16 * ∑ k ∈ Finset.range n, x k * (S x n - S x (k + 1))
      - 4 * ∑ k ∈ Finset.range n, (S x n - S x (k + 1)) * D x k
      + 4 * ∑ k ∈ Finset.range n, (S x n - S x (k + 1)) * D (fun i => -x i) k := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by unfold c; ring
  have e2 : ∑ k ∈ Finset.range n, (-S x n - -S x (k + 1)) * D (fun i => -x i) k =
      - ∑ k ∈ Finset.range n, (S x n - S x (k + 1)) * D (fun i => -x i) k := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ => by ring
  rw [e2] at hN
  rw [e]
  nlinarith


lemma meas_S {Ω : Type*} {m : MeasurableSpace Ω} (X : ℕ → Ω → ℝ) (j : ℕ)
    (h : ∀ i < j, Measurable[m] (X i)) : Measurable[m] (fun ω => S (fun i => X i ω) j) := by
  unfold S
  exact Finset.measurable_sum _ (fun i hi => h i (Finset.mem_range.mp hi))

lemma meas_M {Ω : Type*} {m : MeasurableSpace Ω} (X : ℕ → Ω → ℝ) (j : ℕ)
    (h : ∀ i < j, Measurable[m] (X i)) : Measurable[m] (fun ω => M (fun i => X i ω) j) := by
  induction j with
  | zero => exact measurable_const
  | succ j ih =>
    simp only [M_succ]
    exact (ih (fun i hi => h i (by omega))).max (meas_S X (j + 1) h)

lemma meas_c {Ω : Type*} {m : MeasurableSpace Ω} (X : ℕ → Ω → ℝ) (k : ℕ)
    (h : ∀ i ≤ k, Measurable[m] (X i)) : Measurable[m] (fun ω => c (fun i => X i ω) k) := by
  have h1 : ∀ i < k + 1, Measurable[m] (X i) := fun i hi => h i (by omega)
  have h2 : ∀ i < k + 1, Measurable[m] ((fun i ω => -X i ω) i) := fun i hi => (h1 i hi).neg
  have h3 : ∀ i < k, Measurable[m] (X i) := fun i hi => h i (by omega)
  have h4 : ∀ i < k, Measurable[m] ((fun i ω => -X i ω) i) := fun i hi => (h3 i hi).neg
  unfold c D
  have a := (h k le_rfl).const_mul 16
  have b := ((meas_M X (k + 1) h1).sub (meas_M X k h3)).const_mul 4
  have d := ((meas_M _ (k + 1) h2).sub (meas_M _ k h4)).const_mul 4
  exact (a.sub b).add d

lemma key {Ω : Type*} {m0 : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m0) (k : ℕ) (Z Y C : Ω → ℝ) (hZ : MemLp Z 2 P) (hY : MemLp Y 2 P)
    (hC : StronglyMeasurable[ℱ k] C) (hCb : ∀ ω, |C ω| ≤ 24 * |Z ω|) :
    ∫ ω, Y ω * C ω ∂P ≤ 24 * ∫ ω, |Z ω * (P[Y | ℱ k]) ω| ∂P := by
  have hCae : AEStronglyMeasurable C P := (hC.mono (ℱ.le k)).aestronglyMeasurable
  have hCL2 : MemLp C 2 P := by
    refine MemLp.of_le (hZ.const_mul 24) hCae (Eventually.of_forall fun ω => ?_)
    simp only [Real.norm_eq_abs, abs_mul]
    simpa using hCb ω
  have hCY : Integrable (C * Y) P := hCL2.integrable_mul hY
  have hcond : MemLp (P[Y | ℱ k]) 2 P := hY.condExp one_le_two
  have hZc : Integrable (fun ω => |Z ω * (P[Y | ℱ k]) ω|) P := (hZ.integrable_mul hcond).abs
  have e1 : ∫ ω, Y ω * C ω ∂P = ∫ ω, C ω * (P[Y | ℱ k]) ω ∂P := by
    calc ∫ ω, Y ω * C ω ∂P = ∫ ω, (C * Y) ω ∂P := by
            congr 1; ext ω; simp [mul_comm]
      _ = ∫ ω, (P[C * Y | ℱ k]) ω ∂P := (integral_condExp (ℱ.le k)).symm
      _ = ∫ ω, (C * P[Y | ℱ k]) ω ∂P :=
            integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hC hCY (hY.integrable one_le_two))
      _ = _ := rfl
  rw [e1, ← integral_const_mul]
  refine le_trans (le_abs_self _) (le_trans (abs_integral_le_integral_abs) ?_)
  refine integral_mono_of_nonneg (Eventually.of_forall fun ω => abs_nonneg _) (hZc.const_mul 24)
    (Eventually.of_forall fun ω => ?_)
  simp only [abs_mul]
  have := hCb ω
  have := abs_nonneg ((P[Y | ℱ k]) ω)
  nlinarith

end EthierKurtz.SMI.MaximalSqLeAux

open EthierKurtz.SMI.MaximalSqLeAux in
theorem solution {Ω : Type*} {m0 : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m0) (X : ℕ → Ω → ℝ) (hadapt : ∀ k, Measurable[ℱ k] (X k))
    (hL2 : ∀ k, MemLp (X k) 2 P) (n : ℕ) :
    ∫ ω, (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun j => (∑ k ∈ Finset.range j, X k ω) ^ 2) ∂P ≤
      8 * ∑ k ∈ Finset.range n, ∫ ω, X k ω ^ 2 ∂P +
      24 * ∑ k ∈ Finset.range n,
        ∫ ω, |X k ω * (P[fun ω' => ∑ j ∈ Finset.Ico (k + 1) n, X j ω' | ℱ k]) ω| ∂P := by
  have hY : ∀ k, MemLp (fun ω => ∑ j ∈ Finset.Ico (k + 1) n, X j ω) 2 P :=
    fun k => memLp_finsetSum _ fun j _ => hL2 j
  have hCm : ∀ k, StronglyMeasurable[ℱ k] (fun ω => c (fun i => X i ω) k) := fun k =>
    (meas_c X k fun i hi => (hadapt i).mono (ℱ.mono hi) le_rfl).stronglyMeasurable
  have hCL2 : ∀ k, MemLp (fun ω => c (fun i => X i ω) k) 2 P := by
    intro k
    refine MemLp.of_le ((hL2 k).const_mul 24) ((hCm k).mono (ℱ.le k)).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    simp only [Real.norm_eq_abs, abs_mul]
    simpa using abs_c_le (fun i => X i ω) k
  have hint : Integrable (fun ω => 8 * ∑ k ∈ Finset.range n, X k ω ^ 2 +
      ∑ k ∈ Finset.range n, (∑ j ∈ Finset.Ico (k + 1) n, X j ω) * c (fun i => X i ω) k) P := by
    refine Integrable.add ((integrable_finsetSum _ fun k _ => (hL2 k).integrable_sq).const_mul 8)
      (integrable_finsetSum _ fun k _ => (hY k).integrable_mul (hCL2 k))
  calc _ ≤ ∫ ω, (8 * ∑ k ∈ Finset.range n, X k ω ^ 2 +
      ∑ k ∈ Finset.range n, (∑ j ∈ Finset.Ico (k + 1) n, X j ω) * c (fun i => X i ω) k) ∂P := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun ω => ?_) hint
          (Eventually.of_forall fun ω => pointwise (fun i => X i ω) n)
        exact Finset.le_sup'_of_le _ (Finset.mem_range.mpr (Nat.succ_pos n)) (sq_nonneg _)
    _ = 8 * ∑ k ∈ Finset.range n, ∫ ω, X k ω ^ 2 ∂P +
        ∑ k ∈ Finset.range n, ∫ ω, (∑ j ∈ Finset.Ico (k + 1) n, X j ω) * c (fun i => X i ω) k ∂P := by
        have i1 : ∀ k ∈ Finset.range n, Integrable (fun ω => X k ω ^ 2) P :=
          fun k _ => (hL2 k).integrable_sq
        have i2 : ∀ k ∈ Finset.range n, Integrable
            (fun ω => (∑ j ∈ Finset.Ico (k + 1) n, X j ω) * c (fun i => X i ω) k) P :=
          fun k _ => (hY k).integrable_mul (hCL2 k)
        have i3 : Integrable (fun ω => 8 * ∑ k ∈ Finset.range n, X k ω ^ 2) P :=
          (integrable_finsetSum _ i1).const_mul 8
        have i4 : Integrable (fun ω => ∑ k ∈ Finset.range n,
            (∑ j ∈ Finset.Ico (k + 1) n, X j ω) * c (fun i => X i ω) k) P :=
          integrable_finsetSum _ i2
        rw [integral_add i3 i4, integral_const_mul, integral_finsetSum _ i1,
          integral_finsetSum _ i2]
    _ ≤ _ := by
        gcongr
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        exact key P ℱ k (X k) _ _ (hL2 k) (hY k) (hCm k) (fun ω => abs_c_le (fun i => X i ω) k)
