-- Prove2me | solution 1 for BinaryThreeLCC.Main.lazy_random_matrix_mixing
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:08:10.97368+00:00
-- url     : https://prove2.me/submissions/51d53210-1e1e-4c88-860f-33e76313acbc

import Definitions.hex_7c.hex_f4.Def_BinaryThreeLCC_Main_RandomMatrices

set_option autoImplicit false

open BinaryThreeLCC.Main

namespace P2M_18462fca

open Matrix MeasureTheory ProbabilityTheory

lemma lambda1_eq {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (hA : A.IsHermitian) (hn : 2 ≤ Fintype.card n) :
    AlonMilman.PropertyT.lambda1 A = hA.eigenvalues₀ ⟨Fintype.card n - 2, by omega⟩ := by
  unfold AlonMilman.PropertyT.lambda1
  rw [dif_pos ⟨hA, hn⟩]

/-- Rayleigh bound orthogonal to the bottom eigenvector. -/
lemma rayleigh_lower {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (hA : A.IsHermitian) (hn : 2 ≤ Fintype.card n) :
    ∃ v₀ : n → ℝ, ∀ y : n → ℝ, y ⬝ᵥ v₀ = 0 →
      AlonMilman.PropertyT.lambda1 A * (y ⬝ᵥ y) ≤ y ⬝ᵥ (A *ᵥ y) := by
  rw [lambda1_eq A hA hn]
  set e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin _) with he
  set k0 : Fin (Fintype.card n) := ⟨Fintype.card n - 1, by omega⟩ with hk0
  set k1 : Fin (Fintype.card n) := ⟨Fintype.card n - 2, by omega⟩ with hk1
  set b := hA.eigenvectorBasis with hb
  refine ⟨⇑(b (e k0)), ?_⟩
  intro y hy
  have hrepr : y = ∑ i, (y ⬝ᵥ ⇑(b i)) • ⇑(b i) := by
    have h1 := b.sum_repr' (WithLp.toLp 2 y)
    have h2 := congrArg WithLp.ofLp h1
    rw [WithLp.ofLp_sum] at h2
    simp only [WithLp.ofLp_smul, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial] at h2
    conv_lhs => rw [← h2]
  have hAb : ∀ i, A *ᵥ ⇑(b i) = (hA.eigenvalues i) • ⇑(b i) := fun i => hA.mulVec_eigenvectorBasis i
  have horth := b.orthonormal
  rw [orthonormal_iff_ite] at horth
  have hdot : ∀ i j, (⇑(b i) : n → ℝ) ⬝ᵥ ⇑(b j) = if i = j then 1 else 0 := by
    intro i j
    have := horth i j
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at this
    rw [dotProduct_comm]
    exact this
  -- coefficients
  set c : n → ℝ := fun i => y ⬝ᵥ ⇑(b i) with hc
  have hyy : y ⬝ᵥ y = ∑ i, c i ^ 2 := by
    have h := congrArg (fun z => y ⬝ᵥ z) hrepr
    simp only at h
    rw [h, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dotProduct_smul, smul_eq_mul, sq]
  have hyAy : y ⬝ᵥ (A *ᵥ y) = ∑ i, hA.eigenvalues i * c i ^ 2 := by
    have h := congrArg (fun z => y ⬝ᵥ (A *ᵥ z)) hrepr
    simp only at h
    rw [h, mulVec_sum, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_smul, hAb, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    simp only [c]
    ring
  rw [hyy, hyAy, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : i = e k0
  · have : c i = 0 := by simp only [c, hi]; exact hy
    rw [this]
    simp
  · have hle : hA.eigenvalues₀ k1 ≤ hA.eigenvalues i := by
      have : hA.eigenvalues i = hA.eigenvalues₀ (e.symm i) := rfl
      rw [this]
      apply hA.eigenvalues₀_antitone
      rw [Fin.le_def]
      have hne : e.symm i ≠ k0 := by
        intro h
        apply hi
        rw [← h]
        simp
      have h1 : (e.symm i).val ≠ Fintype.card n - 1 := by
        intro h
        apply hne
        exact Fin.ext h
      have h2 := (e.symm i).isLt
      simp only [k1]
      omega
    have : 0 ≤ c i ^ 2 := sq_nonneg _
    nlinarith


lemma spectral_upper {n : Type} [Fintype n] [DecidableEq n] (Q : Matrix n n ℝ)
    (hQ : Q.IsHermitian) (hn : 2 ≤ Fintype.card n) (hQ1 : Q *ᵥ 1 = 1)
    (hQle : ∀ z : n → ℝ, z ⬝ᵥ (Q *ᵥ z) ≤ z ⬝ᵥ z) (g : n → ℝ) (hg : g ⬝ᵥ 1 = 0) :
    g ⬝ᵥ (Q *ᵥ g) ≤ secondLargest Q * (g ⬝ᵥ g) := by
  obtain ⟨v₀, hv₀⟩ := rayleigh_lower (-Q) hQ.neg hn
  unfold secondLargest
  set l2 := AlonMilman.PropertyT.lambda1 (-Q) with hl2
  have hneg : ∀ y : n → ℝ, y ⬝ᵥ ((-Q) *ᵥ y) = -(y ⬝ᵥ (Q *ᵥ y)) := by
    intro y
    simp [neg_mulVec]
  have hgg : 0 ≤ g ⬝ᵥ g := by
    simp only [dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hnpos : (0 : ℝ) < Fintype.card n := by
    have : 0 < Fintype.card n := by omega
    exact_mod_cast this
  have h11 : (1 : n → ℝ) ⬝ᵥ 1 = Fintype.card n := by simp
  have hQT : Qᵀ = Q := by
    have := hQ
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
    exact this
  have h1Q : ∀ w : n → ℝ, (1 : n → ℝ) ⬝ᵥ (Q *ᵥ w) = (1 : n → ℝ) ⬝ᵥ w := by
    intro w
    rw [dotProduct_mulVec, ← mulVec_transpose, hQT, hQ1]
  have hg1 : (1 : n → ℝ) ⬝ᵥ g = 0 := by rw [dotProduct_comm]; exact hg
  by_cases hl : l2 ≤ -1
  · have := hQle g
    nlinarith
  · push Not at hl
    set a := (1 : n → ℝ) ⬝ᵥ v₀ with ha
    set c := g ⬝ᵥ v₀ with hc
    have ha0 : a ≠ 0 := by
      intro ha0
      have := hv₀ 1 ha0
      rw [hneg, h1Q, h11] at this
      nlinarith
    have hy := hv₀ (a • g - c • (1 : n → ℝ)) (by
      simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul]
      rw [← ha, ← hc]
      ring)
    rw [hneg] at hy
    simp only [mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, hQ1, h1Q, hg, hg1, h11] at hy
    have ha2 : 0 < a ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 ha0))
    have hc2 : 0 ≤ c ^ 2 * Fintype.card n * (1 + l2) := by
      have : 0 ≤ 1 + l2 := by linarith
      positivity
    have key : a ^ 2 * (g ⬝ᵥ (Q *ᵥ g) - -l2 * (g ⬝ᵥ g)) ≤ 0 := by nlinarith
    have := (mul_nonpos_iff.mp key)
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · linarith
    · linarith


section alg

variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def avg (z : V → ℝ) : ℝ := (∑ v, z v) / Fintype.card V
noncomputable def cen (z : V → ℝ) : V → ℝ := fun v => z v - avg z
noncomputable def cnorm (z : V → ℝ) : ℝ := ∑ v, (z v - avg z) ^ 2
noncomputable def Cm (A : Matrix V V ℝ) (a v : V) : ℝ := A a v - (∑ w, A a w) / Fintype.card V
noncomputable def Kq (A : Matrix V V ℝ) (a b : V) : ℝ := ∑ v, Cm A a v * Cm A b v

lemma cnorm_nonneg (z : V → ℝ) : 0 ≤ cnorm z :=
  Finset.sum_nonneg fun v _ => sq_nonneg _

lemma centered_vecMul (y : V → ℝ) (A : Matrix V V ℝ) (v : V) :
    (y ᵥ* A) v - avg (y ᵥ* A) = ∑ a, y a * Cm A a v := by
  simp only [avg, Cm, vecMul, dotProduct, mul_sub, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_sum, mul_div_assoc]

lemma cnorm_vecMul (y : V → ℝ) (A : Matrix V V ℝ) :
    cnorm (y ᵥ* A) = ∑ a, ∑ b, y a * y b * Kq A a b := by
  unfold cnorm
  have h1 : ∀ v, ((y ᵥ* A) v - avg (y ᵥ* A)) ^ 2 =
      ∑ a, ∑ b, y a * y b * (Cm A a v * Cm A b v) := by
    intro v
    rw [centered_vecMul, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [Finset.sum_congr rfl (fun v _ => h1 v)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Kq, Finset.mul_sum]

lemma cnorm_le_sq (z : V → ℝ) : cnorm z ≤ ∑ v, z v ^ 2 := by
  unfold cnorm
  by_cases hn : (Fintype.card V : ℝ) = 0
  · have : avg z = 0 := by simp [avg, hn]
    simp [this]
  · have hS : ∑ v, z v = Fintype.card V * avg z := by
      unfold avg
      field_simp
    have : ∑ v, (z v - avg z) ^ 2 = ∑ v, z v ^ 2 - Fintype.card V * avg z ^ 2 := by
      have e1 : ∀ v, (z v - avg z) ^ 2 = z v ^ 2 - 2 * avg z * z v + avg z ^ 2 := fun v => by ring
      rw [Finset.sum_congr rfl (fun v _ => e1 v), Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hS]
      simp
      ring
    rw [this]
    have : (0:ℝ) ≤ Fintype.card V * avg z ^ 2 := by positivity
    linarith

lemma avg_add_const (z : V → ℝ) (c : ℝ) (hn : (Fintype.card V : ℝ) ≠ 0) :
    avg (fun v => z v + c) = avg z + c := by
  unfold avg
  rw [Finset.sum_add_distrib]
  simp
  field_simp

lemma cnorm_add_const (z : V → ℝ) (c : ℝ) (hn : (Fintype.card V : ℝ) ≠ 0) :
    cnorm (fun v => z v + c) = cnorm z := by
  unfold cnorm
  rw [avg_add_const z c hn]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

lemma vecMul_colStoch (y : V → ℝ) (A : Matrix V V ℝ) (hA : ColumnStochastic A) :
    y ᵥ* A = fun v => (cen y ᵥ* A) v + avg y := by
  funext v
  have hcol : ∑ a, A a v = 1 := hA.2 v
  simp only [vecMul, dotProduct, cen, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hcol]
  ring

lemma col_ineq (w g : V → ℝ) (v : V) (hw : ∀ a, 0 ≤ 2 * w a - (if a = v then 1 else 0))
    (hsum : ∑ a, w a = 1) :
    (∑ a, g a * w a) ^ 2 ≤
      (∑ a, g a * w a) * g v + (1/2) * ∑ a, w a * g a ^ 2 - (1/2) * g v ^ 2 := by
  set s := ∑ a, g a * w a with hs
  set t := 2 * s - g v with ht
  have h0 : 0 ≤ ∑ a, (2 * w a - (if a = v then 1 else 0)) * (g a - t) ^ 2 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hw a) (sq_nonneg _)
  have hexp : ∑ a, (2 * w a - (if a = v then 1 else 0)) * (g a - t) ^ 2 =
      2 * ∑ a, w a * g a ^ 2 - 4 * t * s + 2 * t ^ 2 * ∑ a, w a - (g v - t) ^ 2 := by
    have : ∀ a, (2 * w a - (if a = v then 1 else 0)) * (g a - t) ^ 2 =
        2 * (w a * g a ^ 2) - 4 * t * (g a * w a) + 2 * t ^ 2 * w a -
          (if a = v then (g a - t) ^ 2 else 0) := by
      intro a
      split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun a _ => this a)]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hs]
  rw [hexp, hsum] at h0
  rw [ht] at h0
  nlinarith

/-- The pointwise (per-sample) inequality. -/
lemma sample_ineq (y : V → ℝ) (A : Matrix V V ℝ) (hA : ColumnStochastic A) (hL : HalfLazy A)
    (hn : (Fintype.card V : ℝ) ≠ 0) :
    cnorm (y ᵥ* A) ≤ ∑ a, ∑ v, (cen y a * cen y v + cen y a ^ 2 / 2) * A a v -
      (∑ a, cen y a ^ 2) / 2 := by
  rw [vecMul_colStoch y A hA, cnorm_add_const _ _ hn]
  set g := cen y
  refine le_trans (cnorm_le_sq _) ?_
  have hcol : ∀ v, (g ᵥ* A) v ^ 2 ≤
      (∑ a, g a * A a v) * g v + (1/2) * ∑ a, A a v * g a ^ 2 - (1/2) * g v ^ 2 := by
    intro v
    apply col_ineq (fun a => A a v) g v
    · intro a
      have h1 := hL a v
      have h2 := hA.1 v a
      simp only [transpose_apply] at h2
      by_cases hav : a = v
      · subst hav
        simp only [one_apply_eq, mul_one, if_true] at h1 ⊢
        linarith
      · simp only [one_apply_ne hav, mul_zero, if_neg hav] at h1 ⊢
        linarith
    · exact hA.2 v
  refine le_trans (Finset.sum_le_sum fun v _ => hcol v) ?_
  apply le_of_eq
  simp only [Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, add_mul, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun x y => g y * A y x * g x)]
  rw [Finset.sum_comm (f := fun x y => 1 / 2 * (A y x * g y ^ 2))]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun v _ => ?_
      ring
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun v _ => ?_
      ring
  · rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring

lemma pair_bound (z : V → ℝ) (u u' : V) : (z u - z u') ^ 2 ≤ 2 * cnorm z := by
  by_cases huu : u = u'
  · subst huu
    have := cnorm_nonneg z
    simp only [sub_self]
    nlinarith
  · have h1 : (z u - avg z) ^ 2 + (z u' - avg z) ^ 2 ≤ cnorm z := by
      unfold cnorm
      have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {u, u'})
        (fun v _ _ => sq_nonneg (z v - avg z))
      rw [Finset.sum_pair huu] at this
      exact this
    nlinarith [sq_nonneg ((z u - avg z) + (z u' - avg z))]

end alg


section meas

variable {V : Type} [Fintype V] [DecidableEq V]

lemma measurable_entry {α : Type*} [MeasurableSpace α] {F : α → Matrix V V ℝ}
    (hF : Measurable F) (i j : V) : Measurable (fun x => F x i j) :=
  (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hF)

lemma measurable_of_entries {α : Type*} [MeasurableSpace α] {F : α → Matrix V V ℝ}
    (h : ∀ i j, Measurable (fun x => F x i j)) : Measurable F :=
  measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => h i j

lemma matrixProduct_zero (A : Fin 0 → Matrix V V ℝ) : matrixProduct A = 1 := by
  simp [matrixProduct]

lemma matrixProduct_succ {r : ℕ} (A : Fin (r + 1) → Matrix V V ℝ) :
    matrixProduct A = matrixProduct (fun j => A j.succ) * A 0 := by
  simp [matrixProduct, List.ofFn_succ, List.reverse_cons, List.prod_append]

lemma measurable_matrixProduct {α : Type*} [MeasurableSpace α] :
    ∀ (r : ℕ) (A : Fin r → α → Matrix V V ℝ), (∀ j, Measurable (A j)) →
      Measurable (fun x => matrixProduct (fun j => A j x))
  | 0, A, _ => by simp only [matrixProduct_zero]; exact measurable_const
  | r + 1, A, hA => by
    simp only [matrixProduct_succ]
    have ih := measurable_matrixProduct r (fun j => A j.succ) (fun j => hA j.succ)
    apply measurable_of_entries
    intro i j
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun k _ =>
      (measurable_entry ih i k).mul (measurable_entry (hA 0) k j)

lemma colStoch_one : ColumnStochastic (1 : Matrix V V ℝ) := by
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · simp only [transpose_apply, one_apply]
    split_ifs <;> norm_num
  · simp [transpose_apply, one_apply]

lemma colStoch_mul {A B : Matrix V V ℝ} (hA : ColumnStochastic A) (hB : ColumnStochastic B) :
    ColumnStochastic (A * B) := by
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · simp only [transpose_apply, mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hA.1 k y) (hB.1 x k)
  · simp only [transpose_apply, mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    have h1 : ∀ k, ∑ y, A y k = 1 := fun k => hA.2 k
    have h2 : ∑ k, B k x = 1 := hB.2 x
    simp [h1, h2]

lemma colStoch_matrixProduct : ∀ (r : ℕ) (A : Fin r → Matrix V V ℝ),
    (∀ j, ColumnStochastic (A j)) → ColumnStochastic (matrixProduct A)
  | 0, A, _ => by rw [matrixProduct_zero]; exact colStoch_one
  | r + 1, A, hA => by
    rw [matrixProduct_succ]
    exact colStoch_mul (colStoch_matrixProduct r _ fun j => hA j.succ) (hA 0)

lemma colStoch_entry_le {A : Matrix V V ℝ} (hA : ColumnStochastic A) (i j : V) : A i j ≤ 1 := by
  have h : ∑ y, A y j = 1 := hA.2 j
  have : A i j ≤ ∑ y, A y j :=
    Finset.single_le_sum (f := fun y => A y j) (fun y _ => hA.1 j y) (Finset.mem_univ i)
  linarith

lemma colStoch_entry_nonneg {A : Matrix V V ℝ} (hA : ColumnStochastic A) (i j : V) :
    0 ≤ A i j := hA.1 j i

lemma measurableSet_good :
    MeasurableSet {A : Matrix V V ℝ | ColumnStochastic A ∧ HalfLazy A} := by
  have h1 : ∀ i j : V, Measurable (fun A : Matrix V V ℝ => A i j) :=
    fun i j => measurable_entry measurable_id i j
  simp only [ColumnStochastic, MarkovMixing.IsStochastic, HalfLazy, Matrix.transpose_apply,
    Set.setOf_and, Set.setOf_forall]
  refine ((MeasurableSet.iInter fun x => MeasurableSet.iInter fun y =>
    measurableSet_le measurable_const (h1 y x)).inter
    (MeasurableSet.iInter fun x => measurableSet_eq_fun
      (Finset.measurable_sum _ fun y _ => h1 y x) measurable_const)).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      measurableSet_le measurable_const (h1 i j))

end meas


section bounds

variable {V : Type} [Fintype V] [DecidableEq V]

lemma abs_vecMul_le (h : V → ℝ) {B : Matrix V V ℝ} (hB : ColumnStochastic B) (v : V) :
    |(h ᵥ* B) v| ≤ ∑ a, |h a| := by
  simp only [vecMul, dotProduct]
  calc |∑ a, h a * B a v| ≤ ∑ a, |h a * B a v| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, |h a| := Finset.sum_le_sum fun a _ => by
        rw [abs_mul, abs_of_nonneg (colStoch_entry_nonneg hB a v)]
        exact mul_le_of_le_one_right (abs_nonneg _) (colStoch_entry_le hB a v)

lemma cnorm_vecMul_le (h : V → ℝ) {B : Matrix V V ℝ} (hB : ColumnStochastic B) :
    cnorm (h ᵥ* B) ≤ Fintype.card V * (∑ a, |h a|) ^ 2 := by
  refine le_trans (cnorm_le_sq _) ?_
  calc ∑ v, (h ᵥ* B) v ^ 2 ≤ ∑ _v : V, (∑ a, |h a|) ^ 2 := Finset.sum_le_sum fun v _ => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_vecMul_le h hB v) 2
    _ = _ := by simp

lemma abs_Cm_le {A : Matrix V V ℝ} (hA : ColumnStochastic A) (hn : (0:ℝ) < Fintype.card V)
    (a v : V) : |Cm A a v| ≤ 1 := by
  unfold Cm
  have h1 := colStoch_entry_nonneg hA a v
  have h2 := colStoch_entry_le hA a v
  have h3 : 0 ≤ (∑ w, A a w) / Fintype.card V :=
    div_nonneg (Finset.sum_nonneg fun w _ => colStoch_entry_nonneg hA a w) hn.le
  have h4 : (∑ w, A a w) / Fintype.card V ≤ 1 := by
    rw [div_le_one hn]
    calc ∑ w, A a w ≤ ∑ _w : V, (1:ℝ) := Finset.sum_le_sum fun w _ => colStoch_entry_le hA a w
      _ = Fintype.card V := by simp
  rw [abs_le]
  constructor <;> linarith

lemma abs_Kq_le {A : Matrix V V ℝ} (hA : ColumnStochastic A) (hn : (0:ℝ) < Fintype.card V)
    (a b : V) : |Kq A a b| ≤ Fintype.card V := by
  unfold Kq
  calc |∑ v, Cm A a v * Cm A b v| ≤ ∑ v, |Cm A a v * Cm A b v| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v : V, (1:ℝ) := Finset.sum_le_sum fun v _ => by
        rw [abs_mul]
        exact mul_le_one₀ (abs_Cm_le hA hn a v) (abs_nonneg _) (abs_Cm_le hA hn b v)
    _ = Fintype.card V := by simp

lemma measurable_cnorm : Measurable (fun z : V → ℝ => cnorm z) := by
  unfold cnorm avg
  exact Finset.measurable_sum _ fun v _ =>
    ((measurable_pi_apply v).sub
      ((Finset.measurable_sum _ fun w _ => measurable_pi_apply w).div_const _)).pow_const 2

lemma measurable_vecMul_entry {α : Type*} [MeasurableSpace α] {F : α → Matrix V V ℝ}
    (hF : Measurable F) (h : V → ℝ) (v : V) : Measurable (fun x => (h ᵥ* F x) v) := by
  simp only [vecMul, dotProduct]
  exact Finset.measurable_sum _ fun a _ => measurable_const.mul (measurable_entry hF a v)

lemma measurable_vecMul {α : Type*} [MeasurableSpace α] {F : α → Matrix V V ℝ}
    (hF : Measurable F) (h : V → ℝ) : Measurable (fun x => h ᵥ* F x) :=
  measurable_pi_iff.mpr fun v => measurable_vecMul_entry hF h v

lemma measurable_Kq (a b : V) : Measurable (fun A : Matrix V V ℝ => Kq A a b) := by
  unfold Kq Cm
  have h1 : ∀ i j : V, Measurable (fun A : Matrix V V ℝ => A i j) :=
    fun i j => measurable_entry measurable_id i j
  exact Finset.measurable_sum _ fun v _ =>
    ((h1 a v).sub ((Finset.measurable_sum _ fun w _ => h1 a w).div_const _)).mul
      ((h1 b v).sub ((Finset.measurable_sum _ fun w _ => h1 b w).div_const _))

end bounds

lemma integrable_of_bound' {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsFiniteMeasure μ]
    {f : S → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ᵐ s ∂μ, |f s| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (by
    filter_upwards [hC] with s hs
    rwa [Real.norm_eq_abs])

lemma step_bound {S : Type*} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    {V : Type} [Fintype V] [DecidableEq V] (hV : 2 ≤ Fintype.card V)
    (M : S → Matrix V V ℝ) (hM : Measurable M)
    (hsample : ∀ᵐ s ∂μ, ColumnStochastic (M s) ∧ HalfLazy (M s))
    (hmean : DoublyStochastic (meanMatrix μ M))
    (gap : ℝ) (hspectral : secondLargest (symmetrized (meanMatrix μ M)) ≤ 1 - gap)
    (y : V → ℝ) :
    ∫ s, cnorm (y ᵥ* M s) ∂μ ≤ (1 - gap) * cnorm y := by
  have hn : (0:ℝ) < Fintype.card V := by
    have : 0 < Fintype.card V := by omega
    exact_mod_cast this
  have hn' : (Fintype.card V : ℝ) ≠ 0 := hn.ne'
  set g := cen y with hg
  set P := meanMatrix μ M with hP
  have hentry : ∀ a v, Integrable (fun s => M s a v) μ := fun a v =>
    integrable_of_bound' (measurable_entry hM a v) 1 (by
      filter_upwards [hsample] with s hs
      rw [abs_le]
      exact ⟨by linarith [colStoch_entry_nonneg hs.1 a v], colStoch_entry_le hs.1 a v⟩)
  set c : V → V → ℝ := fun a v => g a * g v + g a ^ 2 / 2 with hc
  set K0 : ℝ := (∑ a, g a ^ 2) / 2 with hK0
  have hintS : Integrable (fun s => ∑ a, ∑ v, c a v * M s a v) μ :=
    integrable_finset_sum _ fun a _ => integrable_finset_sum _ fun v _ => (hentry a v).const_mul _
  have hintR : Integrable (fun s => ∑ a, ∑ v, c a v * M s a v - K0) μ :=
    hintS.sub (integrable_const _)
  have hintL : Integrable (fun s => cnorm (y ᵥ* M s)) μ :=
    integrable_of_bound' (measurable_cnorm.comp (measurable_vecMul hM y))
      (Fintype.card V * (∑ a, |y a|) ^ 2) (by
        filter_upwards [hsample] with s hs
        rw [abs_of_nonneg (cnorm_nonneg _)]
        exact cnorm_vecMul_le y hs.1)
  have hle : ∫ s, cnorm (y ᵥ* M s) ∂μ ≤ ∫ s, (∑ a, ∑ v, c a v * M s a v - K0) ∂μ :=
    integral_mono_ae hintL hintR (by
      filter_upwards [hsample] with s hs
      exact sample_ineq y (M s) hs.1 hs.2 hn')
  have hR : ∫ s, (∑ a, ∑ v, c a v * M s a v - K0) ∂μ = ∑ a, ∑ v, c a v * P a v - K0 := by
    rw [integral_sub hintS (integrable_const _)]
    rw [integral_finset_sum _ fun a _ => integrable_finset_sum _ fun v _ =>
      (hentry a v).const_mul _]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finset_sum _ fun v _ => (hentry a v).const_mul _]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [integral_const_mul]
    rfl
  have hrow : ∀ a, ∑ v, P a v = 1 := hmean.2.2
  have hcol : ∀ v, ∑ a, P a v = 1 := hmean.1.2
  have hnonneg : ∀ a v, 0 ≤ P a v := hmean.2.1
  have hRP : ∑ a, ∑ v, c a v * P a v - K0 = g ⬝ᵥ (P *ᵥ g) := by
    simp only [hc, hK0, add_mul, Finset.sum_add_distrib, dotProduct, mulVec, Finset.mul_sum]
    have : ∑ a, ∑ v, g a ^ 2 / 2 * P a v = (∑ a, g a ^ 2) / 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.mul_sum, hrow a, mul_one]
    rw [this, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun v _ => ?_
    ring
  set Q := symmetrized P with hQ
  have hsymm : ∀ z : V → ℝ, z ⬝ᵥ (Q *ᵥ z) = z ⬝ᵥ (P *ᵥ z) := by
    intro z
    simp only [hQ, symmetrized, smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add,
      smul_eq_mul]
    rw [mulVec_transpose, dotProduct_comm z (z ᵥ* P), ← dotProduct_mulVec]
    ring
  have hQherm : Q.IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j => ?_
    simp only [star_trivial, hQ, symmetrized, Matrix.smul_apply, Matrix.add_apply,
      transpose_apply, smul_eq_mul]
    ring
  have hQ1 : Q *ᵥ 1 = 1 := by
    funext i
    simp only [hQ, symmetrized, mulVec, dotProduct, Pi.one_apply, mul_one, Matrix.smul_apply,
      Matrix.add_apply, transpose_apply, smul_eq_mul]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hrow i, hcol i]
    norm_num
  have hQle : ∀ z : V → ℝ, z ⬝ᵥ (Q *ᵥ z) ≤ z ⬝ᵥ z := by
    intro z
    rw [hsymm]
    simp only [dotProduct, mulVec, Finset.mul_sum]
    have key : ∀ a v, z a * (P a v * z v) ≤ P a v * (z a ^ 2 + z v ^ 2) / 2 := by
      intro a v
      have := hnonneg a v
      nlinarith [sq_nonneg (z a - z v), mul_nonneg this (sq_nonneg (z a - z v))]
    calc ∑ a, ∑ v, z a * (P a v * z v) ≤ ∑ a, ∑ v, P a v * (z a ^ 2 + z v ^ 2) / 2 :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun v _ => key a v
      _ = ∑ a, z a * z a := by
          simp only [mul_add, add_div, Finset.sum_add_distrib]
          rw [Finset.sum_comm (f := fun a v => P a v * z v ^ 2 / 2)]
          have h1 : ∀ a, ∑ v, P a v * z a ^ 2 / 2 = z a ^ 2 / 2 := fun a => by
            rw [← Finset.sum_div, ← Finset.sum_mul, hrow a, one_mul]
          have h2 : ∀ v, ∑ a, P a v * z v ^ 2 / 2 = z v ^ 2 / 2 := fun v => by
            rw [← Finset.sum_div, ← Finset.sum_mul, hcol v, one_mul]
          simp only [h1, h2, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          ring
  have hg1 : g ⬝ᵥ 1 = 0 := by
    simp only [hg, cen, dotProduct, Pi.one_apply, mul_one, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, avg]
    field_simp
    ring
  have hspec := spectral_upper Q hQherm hV hQ1 hQle g hg1
  have hgg : g ⬝ᵥ g = cnorm y := by
    simp only [hg, cen, cnorm, dotProduct, sq]
  have hgg0 : 0 ≤ g ⬝ᵥ g := by rw [hgg]; exact cnorm_nonneg y
  calc ∫ s, cnorm (y ᵥ* M s) ∂μ ≤ g ⬝ᵥ (Q *ᵥ g) := by rw [hsymm, ← hRP, ← hR]; exact hle
    _ ≤ secondLargest Q * (g ⬝ᵥ g) := hspec
    _ ≤ (1 - gap) * (g ⬝ᵥ g) := mul_le_mul_of_nonneg_right hspectral hgg0
    _ = (1 - gap) * cnorm y := by rw [hgg]

lemma main_ind {S : Type*} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    {V : Type} [Fintype V] [DecidableEq V] (hV : 2 ≤ Fintype.card V)
    (M : S → Matrix V V ℝ) (hM : Measurable M)
    (hsample : ∀ᵐ s ∂μ, ColumnStochastic (M s) ∧ HalfLazy (M s))
    (gap : ℝ) (hgap : 0 ≤ 1 - gap)
    (hstep : ∀ y : V → ℝ, ∫ s, cnorm (y ᵥ* M s) ∂μ ≤ (1 - gap) * cnorm y) :
    ∀ (r : ℕ) (X : Fin r → S → Matrix V V ℝ), (∀ j, Measurable (X j)) → iIndepFun X μ →
      (∀ j, IdentDistrib (X j) M μ μ) → ∀ h : V → ℝ,
      ∫ s, cnorm (h ᵥ* matrixProduct (fun j => X j s)) ∂μ ≤ (1 - gap) ^ r * cnorm h := by
  have hn : (0:ℝ) < Fintype.card V := by
    have : 0 < Fintype.card V := by omega
    exact_mod_cast this
  set B : V → V → ℝ := fun a b => ∫ s, Kq (M s) a b ∂μ with hB
  have hKM : ∀ a b, Integrable (fun s => Kq (M s) a b) μ := fun a b =>
    integrable_of_bound' ((measurable_Kq a b).comp hM) (Fintype.card V) (by
      filter_upwards [hsample] with s hs
      exact abs_Kq_le hs.1 hn a b)
  have hBy : ∀ y : V → ℝ, ∑ a, ∑ b, y a * y b * B a b ≤ (1 - gap) * cnorm y := by
    intro y
    have : ∑ a, ∑ b, y a * y b * B a b = ∫ s, cnorm (y ᵥ* M s) ∂μ := by
      simp only [cnorm_vecMul]
      rw [integral_finset_sum _ fun a _ => integrable_finset_sum _ fun b _ =>
        (hKM a b).const_mul _]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_finset_sum _ fun b _ => (hKM a b).const_mul _]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [integral_const_mul]
    rw [this]
    exact hstep y
  intro r
  induction r with
  | zero =>
    intro X hX hind hlaw h
    simp only [matrixProduct_zero, vecMul_one, integral_const, probReal_univ, smul_eq_mul,
      one_mul, pow_zero, le_refl]
  | succ r ih =>
    intro X hX hind hlaw h
    have ih' := ih (fun j => X j.succ) (fun j => hX j.succ) (hind.precomp (Fin.succ_injective r))
      (fun j => hlaw j.succ) h
    set Y : S → V → ℝ := fun s => h ᵥ* matrixProduct (fun j : Fin r => X j.succ s) with hY
    have hrw : ∀ s, h ᵥ* matrixProduct (fun j => X j s) = Y s ᵥ* X 0 s := by
      intro s
      rw [matrixProduct_succ, ← vecMul_vecMul]
    have hgood : ∀ j, ∀ᵐ s ∂μ, ColumnStochastic (X j s) ∧ HalfLazy (X j s) := fun j =>
      (hlaw j).symm.ae_mem_snd measurableSet_good hsample
    have hgoodall : ∀ᵐ s ∂μ, ∀ j, ColumnStochastic (X j s) ∧ HalfLazy (X j s) :=
      ae_all_iff.mpr hgood
    have hprod_meas : Measurable (fun s => matrixProduct (fun j : Fin r => X j.succ s)) :=
      measurable_matrixProduct r (fun j => X j.succ) (fun j => hX j.succ)
    have hYmeas : ∀ a, Measurable (fun s => Y s a) := fun a =>
      measurable_vecMul_entry hprod_meas h a
    set H := ∑ a, |h a| with hH
    have hH0 : 0 ≤ H := Finset.sum_nonneg fun a _ => abs_nonneg _
    have hYbound : ∀ᵐ s ∂μ, ∀ a, |Y s a| ≤ H := by
      filter_upwards [hgoodall] with s hs
      intro a
      exact abs_vecMul_le h (colStoch_matrixProduct r _ fun j => (hs j.succ).1) a
    have hKmeas : ∀ a b, Measurable (fun s => Kq (X 0 s) a b) := fun a b =>
      (measurable_Kq a b).comp (hX 0)
    have hKbound : ∀ᵐ s ∂μ, ∀ a b, |Kq (X 0 s) a b| ≤ Fintype.card V := by
      filter_upwards [hgood 0] with s hs
      intro a b
      exact abs_Kq_le hs.1 hn a b
    have hint1 : ∀ a b, Integrable (fun s => Y s a * Y s b * Kq (X 0 s) a b) μ := fun a b =>
      integrable_of_bound' (((hYmeas a).mul (hYmeas b)).mul (hKmeas a b))
        (H * H * Fintype.card V) (by
          filter_upwards [hYbound, hKbound] with s hs1 hs2
          rw [abs_mul, abs_mul]
          exact mul_le_mul (mul_le_mul (hs1 a) (hs1 b) (abs_nonneg _) hH0) (hs2 a b)
            (abs_nonneg _) (mul_nonneg hH0 hH0))
    have hint2 : ∀ a b, Integrable (fun s => Y s a * Y s b) μ := fun a b =>
      integrable_of_bound' ((hYmeas a).mul (hYmeas b)) (H * H) (by
          filter_upwards [hYbound] with s hs1
          rw [abs_mul]
          exact mul_le_mul (hs1 a) (hs1 b) (abs_nonneg _) hH0)
    have hintY : Integrable (fun s => cnorm (Y s)) μ :=
      integrable_of_bound' (measurable_cnorm.comp (measurable_vecMul hprod_meas h))
        (Fintype.card V * H ^ 2) (by
          filter_upwards [hgoodall] with s hs
          rw [abs_of_nonneg (cnorm_nonneg _)]
          exact cnorm_vecMul_le h (colStoch_matrixProduct r _ fun j => (hs j.succ).1))
    have hdisj : Disjoint (Finset.univ.erase (0 : Fin (r+1))) {0} := by simp
    have hindep := hind.indepFun_finset (Finset.univ.erase (0 : Fin (r+1))) {0} hdisj hX
    have hmemT : ∀ j : Fin r, j.succ ∈ Finset.univ.erase (0 : Fin (r+1)) := fun j =>
      Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, Finset.mem_univ _⟩
    have hab : ∀ a b, ∫ s, Y s a * Y s b * Kq (X 0 s) a b ∂μ =
        (∫ s, Y s a * Y s b ∂μ) * B a b := by
      intro a b
      have hm := measurable_matrixProduct r
        (fun j (t : (Finset.univ.erase (0 : Fin (r+1))) → Matrix V V ℝ) => t ⟨j.succ, hmemT j⟩)
        (fun j => measurable_pi_apply _)
      have hφ : Measurable (fun t : (Finset.univ.erase (0 : Fin (r+1))) → Matrix V V ℝ =>
          (h ᵥ* matrixProduct (fun j : Fin r => t ⟨j.succ, hmemT j⟩)) a *
          (h ᵥ* matrixProduct (fun j : Fin r => t ⟨j.succ, hmemT j⟩)) b) :=
        (measurable_vecMul_entry hm h a).mul (measurable_vecMul_entry hm h b)
      have hψ : Measurable (fun t : ({0} : Finset (Fin (r+1))) → Matrix V V ℝ =>
          Kq (t ⟨0, Finset.mem_singleton_self 0⟩) a b) :=
        (measurable_Kq a b).comp (measurable_pi_apply _)
      have h1 : IndepFun (fun s => Y s a * Y s b) (fun s => Kq (X 0 s) a b) μ :=
        hindep.comp hφ hψ
      rw [h1.integral_fun_mul_eq_mul_integral ((hYmeas a).mul (hYmeas b)).aestronglyMeasurable
        (hKmeas a b).aestronglyMeasurable]
      congr 1
      exact ((hlaw 0).comp (measurable_Kq a b)).integral_eq
    calc ∫ s, cnorm (h ᵥ* matrixProduct (fun j => X j s)) ∂μ
        = ∫ s, ∑ a, ∑ b, Y s a * Y s b * Kq (X 0 s) a b ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
          simp only [hrw, cnorm_vecMul]
      _ = ∑ a, ∑ b, (∫ s, Y s a * Y s b ∂μ) * B a b := by
          rw [integral_finset_sum _ fun a _ => integrable_finset_sum _ fun b _ => hint1 a b]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [integral_finset_sum _ fun b _ => hint1 a b]
          exact Finset.sum_congr rfl fun b _ => hab a b
      _ = ∫ s, ∑ a, ∑ b, Y s a * Y s b * B a b ∂μ := by
          rw [integral_finset_sum _ fun a _ => integrable_finset_sum _ fun b _ =>
            (hint2 a b).mul_const _]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [integral_finset_sum _ fun b _ => (hint2 a b).mul_const _]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [integral_mul_const]
      _ ≤ ∫ s, (1 - gap) * cnorm (Y s) ∂μ := by
          apply integral_mono (integrable_finset_sum _ fun a _ => integrable_finset_sum _
            fun b _ => (hint2 a b).mul_const _) (hintY.const_mul _)
          intro s
          exact hBy (Y s)
      _ = (1 - gap) * ∫ s, cnorm (Y s) ∂μ := integral_const_mul _ _
      _ ≤ (1 - gap) * ((1 - gap) ^ r * cnorm h) := mul_le_mul_of_nonneg_left ih' hgap
      _ = (1 - gap) ^ (r + 1) * cnorm h := by ring

end P2M_18462fca

open P2M_18462fca

theorem solution {S : Type*} [MeasurableSpace S]
    (μ : MeasureTheory.Measure S) [MeasureTheory.IsProbabilityMeasure μ]
    {V : Type} [Fintype V] [DecidableEq V] (hV : 2 ≤ Fintype.card V)
    (M : S → Matrix V V ℝ) (hM : Measurable M)
    (hsample : ∀ᵐ s ∂μ, ColumnStochastic (M s) ∧ HalfLazy (M s))
    (hmean : DoublyStochastic (meanMatrix μ M))
    (gap : ℝ) (hspectral : secondLargest (symmetrized (meanMatrix μ M)) ≤ 1 - gap)
    (r : ℕ) (X : Fin r → S → Matrix V V ℝ) (hX : ∀ j, Measurable (X j))
    (hindependent : ProbabilityTheory.iIndepFun X μ)
    (hlaw : ∀ j, ProbabilityTheory.IdentDistrib (X j) M μ μ) :
    ∀ u u' : V,
      (∫ s, squaredNorm ((matrixProduct (fun j => X j s)).mulVec
        (unitVector u - unitVector u')) ∂μ) ≤
      2 * (Fintype.card V : ℝ) * (1 - gap) ^ r := by
  intro u u'
  have hstep := step_bound μ hV M hM hsample hmean gap hspectral
  have hgap : 0 ≤ 1 - gap := by
    obtain ⟨u1, u2, hne⟩ := Fintype.exists_pair_of_one_lt_card (show 1 < Fintype.card V by omega)
    set z : V → ℝ := unitVector u1 - unitVector u2 with hz
    have hz1 : 1 ≤ cnorm z := by
      have havg : avg z = 0 := by
        simp [avg, hz, unitVector, Finset.sum_sub_distrib]
      unfold cnorm
      rw [havg]
      have h1 : (z u1 - 0) ^ 2 ≤ ∑ v, (z v - 0) ^ 2 :=
        Finset.single_le_sum (f := fun v => (z v - 0) ^ 2) (fun v _ => sq_nonneg _)
          (Finset.mem_univ u1)
      have h2 : z u1 = 1 := by
        simp [hz, unitVector, hne]
      rw [h2] at h1
      linarith
    have h0 : 0 ≤ ∫ s, cnorm (Matrix.vecMul z (M s)) ∂μ :=
      MeasureTheory.integral_nonneg fun s => cnorm_nonneg _
    have := hstep z
    nlinarith
  have hmain := main_ind μ hV M hM hsample gap hgap hstep r X hX hindependent hlaw
  set P : S → Matrix V V ℝ := fun s => matrixProduct (fun j => X j s) with hP
  have hpt : ∀ s, squaredNorm ((P s).mulVec (unitVector u - unitVector u')) ≤
      2 * ∑ w, cnorm (Matrix.vecMul (unitVector w) (P s)) := by
    intro s
    unfold squaredNorm
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    have e1 : ((P s).mulVec (unitVector u - unitVector u')) w =
        (Matrix.vecMul (unitVector w) (P s)) u - (Matrix.vecMul (unitVector w) (P s)) u' := by
      simp [unitVector, Matrix.mulVec_sub, Matrix.mulVec_single_one, Matrix.single_one_vecMul]
    rw [e1]
    exact pair_bound _ u u'
  have hgood : ∀ j, ∀ᵐ s ∂μ, ColumnStochastic (X j s) ∧ HalfLazy (X j s) := fun j =>
    (hlaw j).symm.ae_mem_snd measurableSet_good hsample
  have hgoodall : ∀ᵐ s ∂μ, ∀ j, ColumnStochastic (X j s) ∧ HalfLazy (X j s) :=
    MeasureTheory.ae_all_iff.mpr hgood
  have hPmeas : Measurable P := measurable_matrixProduct r X hX
  have hint : ∀ w, MeasureTheory.Integrable (fun s => cnorm (Matrix.vecMul (unitVector w) (P s))) μ := fun w =>
    integrable_of_bound' (measurable_cnorm.comp (measurable_vecMul hPmeas _))
      (Fintype.card V * (∑ a, |unitVector w a|) ^ 2) (by
        filter_upwards [hgoodall] with s hs
        rw [abs_of_nonneg (cnorm_nonneg _)]
        exact cnorm_vecMul_le _ (colStoch_matrixProduct r _ fun j => (hs j).1))
  have hcu : ∀ w : V, cnorm (unitVector w) ≤ 1 := by
    intro w
    refine le_trans (cnorm_le_sq _) (le_of_eq ?_)
    simp [unitVector, Pi.single_apply]
  have hpow : 0 ≤ (1 - gap) ^ r := pow_nonneg hgap r
  calc ∫ s, squaredNorm ((P s).mulVec (unitVector u - unitVector u')) ∂μ
      ≤ ∫ s, 2 * ∑ w, cnorm (Matrix.vecMul (unitVector w) (P s)) ∂μ := by
        apply MeasureTheory.integral_mono_of_nonneg
        · exact Filter.Eventually.of_forall fun s => by
            simp only [Pi.zero_apply, squaredNorm]
            exact Finset.sum_nonneg fun w _ => sq_nonneg _
        · exact (MeasureTheory.integrable_finset_sum _ fun w _ => hint w).const_mul _
        · exact Filter.Eventually.of_forall hpt
    _ = 2 * ∑ w, ∫ s, cnorm (Matrix.vecMul (unitVector w) (P s)) ∂μ := by
        rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finset_sum _ fun w _ => hint w]
    _ ≤ 2 * ∑ _w : V, (1 - gap) ^ r * 1 := by
        gcongr with w
        exact le_trans (hmain _) (mul_le_mul_of_nonneg_left (hcu w) hpow)
    _ = 2 * (Fintype.card V : ℝ) * (1 - gap) ^ r := by
        simp
        ring
