-- Prove2me | solution 1 for CubicProductLB.lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:45:37.330836+00:00
-- url     : https://prove2.me/submissions/5f1dc80f-676a-4812-9516-e2c4dd367698

import Mathlib
import Definitions.hex_19.hex_b1.Def_CubicProductLB_signCube
import Definitions.hex_2c.hex_34.Def_CubicProductLB_AffineForm
import Definitions.hex_25.hex_ad.Def_CubicProductLB_offDiag

open CubicProductLB

namespace P2M_093b703c

open MvPolynomial Finset

lemma exp_cases {n : ℕ} (m : Fin n →₀ ℕ) (hm : (m.sum fun _ e => e) ≤ 2) :
    m = 0 ∨ (∃ a, m = Finsupp.single a 1) ∨
      (∃ a b, m = Finsupp.single a 1 + Finsupp.single b 1) := by
  classical
  have hc : Multiset.card (Finsupp.toMultiset m) ≤ 2 := by
    rw [Finsupp.card_toMultiset]; exact hm
  have key : Multiset.toFinsupp (Finsupp.toMultiset m) = m := Finsupp.toMultiset_toFinsupp m
  obtain h | h | h : Multiset.card (Finsupp.toMultiset m) = 0 ∨
      Multiset.card (Finsupp.toMultiset m) = 1 ∨ Multiset.card (Finsupp.toMultiset m) = 2 := by
    omega
  · left
    rw [Multiset.card_eq_zero] at h
    rw [← key, h, Multiset.toFinsupp_zero]
  · right; left
    obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp h
    exact ⟨a, by rw [← key, ha, Multiset.toFinsupp_singleton]⟩
  · right; right
    obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp h
    refine ⟨a, b, ?_⟩
    rw [← key, hab, Multiset.insert_eq_cons, ← Multiset.singleton_add, Multiset.toFinsupp_add,
      Multiset.toFinsupp_singleton, Multiset.toFinsupp_singleton]

/-- the formal expansion of a monomial of degree ≤ 2 on the sign cube -/
noncomputable def R {n : ℕ} (m : Fin n →₀ ℕ) (x : Fin n → ZMod 3) : ZMod 3 :=
  (if m = 0 then 1 else 0) + ∑ i, (if m = Finsupp.single i 2 then 1 else 0) +
    ∑ i, (if m = Finsupp.single i 1 then x i else 0) +
    2 * ∑ i, ∑ j, (if i = j then 0 else
      if m = Finsupp.single i 1 + Finsupp.single j 1 then x i * x j else 0)

lemma sq_cube {n : ℕ} {x : Fin n → ZMod 3} (hx : x ∈ signCube n) (i : Fin n) :
    x i * x i = 1 := by
  rcases hx i with h | h <;> rw [h] <;> decide

lemma deg_ne {n : ℕ} {f g : Fin n →₀ ℕ} (h : Finsupp.degree f ≠ Finsupp.degree g) : f ≠ g :=
  fun e => h (by rw [e])

lemma pair_eq_iff {n : ℕ} {a b i j : Fin n} (hab : a ≠ b) (hij : i ≠ j) :
    (Finsupp.single a 1 + Finsupp.single b 1 : Fin n →₀ ℕ) =
        Finsupp.single i 1 + Finsupp.single j 1 ↔
      (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  constructor
  · intro h
    have hi := DFunLike.congr_fun h i
    have hj := DFunLike.congr_fun h j
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at hi hj
    split_ifs at hi hj <;> simp_all
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact add_comm _ _

lemma prod_single_pow {n : ℕ} (x : Fin n → ZMod 3) (a : Fin n) (k : ℕ) :
    (∏ i, x i ^ (Finsupp.single a k : Fin n →₀ ℕ) i) = x a ^ k := by
  classical
  simp [Finsupp.single_apply, pow_ite]

lemma monomial_eval_cube {n : ℕ} {x : Fin n → ZMod 3} (hx : x ∈ signCube n) (m : Fin n →₀ ℕ)
    (hm : (m.sum fun _ e => e) ≤ 2) :
    (∏ i, x i ^ m i) = R m x := by
  classical
  have d0 : ∀ i (k : ℕ), k ≠ 0 → (0 : Fin n →₀ ℕ) ≠ Finsupp.single i k := fun i k hk =>
    deg_ne (by simp [Finsupp.degree_single]; omega)
  have d01 : ∀ i j : Fin n, (0 : Fin n →₀ ℕ) ≠ Finsupp.single i 1 + Finsupp.single j 1 :=
    fun i j => deg_ne (by simp [map_add, Finsupp.degree_single])
  have d12 : ∀ a i : Fin n, Finsupp.single a 1 ≠ Finsupp.single i 2 :=
    fun a i => deg_ne (by simp [Finsupp.degree_single])
  have d1s : ∀ a i j : Fin n, Finsupp.single a 1 ≠ Finsupp.single i 1 + Finsupp.single j 1 :=
    fun a i j => deg_ne (by simp [map_add, Finsupp.degree_single])
  have d11 : ∀ a i : Fin n, Finsupp.single a 1 = Finsupp.single i 1 ↔ a = i :=
    fun a i => Finsupp.single_left_inj one_ne_zero
  rcases exp_cases m hm with rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  · simp only [R, Finsupp.coe_zero, Pi.zero_apply, pow_zero, prod_const_one, if_true]
    simp [d0 _ 2 (by norm_num), d0 _ 1 one_ne_zero, d01]
  · simp only [R]
    have h1 : (∏ i, x i ^ (Finsupp.single a 1 : Fin n →₀ ℕ) i) = x a := by
      simp [Finsupp.single_apply, pow_ite]
    rw [h1]
    simp [d12, d1s, d11, (d0 a 1 one_ne_zero).symm]
  · have h3 : (3 : ZMod 3) = 0 := by decide
    by_cases hab : a = b
    · subst hab
      have e2 : (Finsupp.single a 1 + Finsupp.single a 1 : Fin n →₀ ℕ) = Finsupp.single a 2 := by
        rw [← Finsupp.single_add]
      rw [e2, prod_single_pow]
      have hoff : ∀ i j : Fin n, i ≠ j → Finsupp.single a 2 ≠ Finsupp.single i 1 + Finsupp.single j 1 := by
        intro i j hij h
        have := DFunLike.congr_fun h a
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
          Finsupp.single_apply] at this
        split_ifs at this <;> omega
      have h21 : ∀ i : Fin n, Finsupp.single a 2 ≠ Finsupp.single i 1 := fun i h => d12 i a h.symm
      have h22 : ∀ i : Fin n, Finsupp.single a 2 = Finsupp.single i 2 ↔ a = i :=
        fun i => Finsupp.single_left_inj (by norm_num)
      simp only [R]
      have hz : ∀ i j : Fin n, (if i = j then (0 : ZMod 3) else
          if Finsupp.single a 2 = Finsupp.single i 1 + Finsupp.single j 1 then x i * x j else 0) = 0 := by
        intro i j
        by_cases hij : i = j
        · simp [hij]
        · simp [hij, hoff i j hij]
      simp only [hz, sum_const_zero, mul_zero, add_zero]
      simp [h22, (d0 a 2 (by norm_num)).symm, h21, sq, sq_cube hx a]
    · have hprod : (∏ i, x i ^ ((Finsupp.single a 1 + Finsupp.single b 1 : Fin n →₀ ℕ) i)) =
          x a * x b := by
        simp only [Finsupp.coe_add, Pi.add_apply, pow_add, prod_mul_distrib, prod_single_pow, pow_one]
      rw [hprod]
      have h2 : ∀ i : Fin n, Finsupp.single a 1 + Finsupp.single b 1 ≠ Finsupp.single i 2 := by
        intro i h
        have := DFunLike.congr_fun h a
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at this
        split_ifs at this <;> simp_all
      have hpt : ∀ i j : Fin n, (if i = j then (0 : ZMod 3) else
          if Finsupp.single a 1 + Finsupp.single b 1 = Finsupp.single i 1 + Finsupp.single j 1
          then x i * x j else 0) =
          (if i = a then (if j = b then x a * x b else 0) else 0) +
          (if i = b then (if j = a then x b * x a else 0) else 0) := by
        intro i j
        by_cases hij : i = j
        · subst hij
          by_cases hia : i = a
          · subst hia; simp [hab]
          · simp [hia]
        · simp only [if_neg hij, pair_eq_iff hab hij]
          by_cases hia : i = a <;> by_cases hjb : j = b <;> by_cases hib : i = b <;>
            by_cases hja : j = a <;> simp_all
      simp only [R]
      simp only [hpt, sum_add_distrib]
      have hs1 : (∑ i : Fin n, ∑ j : Fin n, (if i = a then (if j = b then x a * x b else 0) else 0))
          = x a * x b := by simp
      have hs2 : (∑ i : Fin n, ∑ j : Fin n, (if i = b then (if j = a then x b * x a else 0) else 0))
          = x b * x a := by simp
      rw [hs1, hs2]
      have e0 : (Finsupp.single a 1 + Finsupp.single b 1 : Fin n →₀ ℕ) ≠ 0 := (d01 a b).symm
      have e1 : ∀ i : Fin n, Finsupp.single a 1 + Finsupp.single b 1 ≠ Finsupp.single i 1 :=
        fun i h => d1s i a b h.symm
      simp only [e0, h2, e1, if_false, sum_const_zero, zero_add]
      linear_combination (-(x a * x b)) * h3

lemma sum_supp_ite {n : ℕ} (Q : MvPolynomial (Fin n) (ZMod 3)) (m₀ : Fin n →₀ ℕ) (v : ZMod 3) :
    ∑ m ∈ Q.support, Q.coeff m * (if m = m₀ then v else 0) = Q.coeff m₀ * v := by
  classical
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h, zero_mul]

lemma eval_cube {n : ℕ} (Q : MvPolynomial (Fin n) (ZMod 3)) (hQ : Q.totalDegree ≤ 2)
    {x : Fin n → ZMod 3} (hx : x ∈ signCube n) :
    eval x Q = (Q.coeff 0 + ∑ i, Q.coeff (Finsupp.single i 2)) +
      ∑ i, Q.coeff (Finsupp.single i 1) * x i +
      2 * ∑ i, ∑ j, offDiag Q i j * x i * x j := by
  classical
  rw [eval_eq']
  have h1 : ∀ m ∈ Q.support, Q.coeff m * ∏ i, x i ^ m i = Q.coeff m * R m x := by
    intro m hm
    rw [monomial_eval_cube hx m ((le_totalDegree hm).trans hQ)]
  rw [Finset.sum_congr rfl h1]
  have e0 : ∑ m ∈ Q.support, Q.coeff m * (if m = 0 then 1 else 0) = Q.coeff 0 := by
    rw [sum_supp_ite, mul_one]
  have e1 : ∑ m ∈ Q.support, Q.coeff m * ∑ i, (if m = Finsupp.single i 2 then 1 else 0) =
      ∑ i, Q.coeff (Finsupp.single i 2) := by
    simp only [Finset.mul_sum]; rw [Finset.sum_comm]; simp only [sum_supp_ite, mul_one]
  have e2 : ∑ m ∈ Q.support, Q.coeff m * ∑ i, (if m = Finsupp.single i 1 then x i else 0) =
      ∑ i, Q.coeff (Finsupp.single i 1) * x i := by
    simp only [Finset.mul_sum]; rw [Finset.sum_comm]; simp only [sum_supp_ite]
  have e3 : ∑ m ∈ Q.support, Q.coeff m * (2 * ∑ i, ∑ j, (if i = j then 0 else
      if m = Finsupp.single i 1 + Finsupp.single j 1 then x i * x j else 0)) =
      2 * ∑ i, ∑ j, offDiag Q i j * x i * x j := by
    have : ∀ m ∈ Q.support, Q.coeff m * (2 * ∑ i, ∑ j, (if i = j then (0 : ZMod 3) else
        if m = Finsupp.single i 1 + Finsupp.single j 1 then x i * x j else 0)) =
        2 * ∑ i, ∑ j, Q.coeff m * (if i = j then (0 : ZMod 3) else
        if m = Finsupp.single i 1 + Finsupp.single j 1 then x i * x j else 0) := by
      intro m _
      rw [Finset.mul_sum, Finset.mul_sum]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases hij : i = j
    · simp [hij, CubicProductLB.offDiag]
    · simp only [if_neg hij, sum_supp_ite, CubicProductLB.offDiag]
      ring
  simp only [R, mul_add, Finset.sum_add_distrib]
  rw [e0, e1, e2, e3]


lemma schur_det {n r : ℕ} (C : Matrix (Fin n) (Fin n) (ZMod 3)) (u v : Fin r → Fin n)
    (i j : Fin n) (hM : IsUnit (C.submatrix u v).det) :
    (C.submatrix (Sum.elim u (fun _ : Fin 1 => i)) (Sum.elim v (fun _ : Fin 1 => j))).det =
    (C.submatrix u v).det *
      (C i j - ∑ a, ∑ b, C i (v a) * (C.submatrix u v)⁻¹ a b * C (u b) j) := by
  have hblk : C.submatrix (Sum.elim u (fun _ : Fin 1 => i)) (Sum.elim v (fun _ : Fin 1 => j)) =
      Matrix.fromBlocks (C.submatrix u v) (C.submatrix u (fun _ : Fin 1 => j))
        (C.submatrix (fun _ : Fin 1 => i) v) (C.submatrix (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)) := by
    ext (a|a) (b|b) <;> rfl
  let _ : Invertible (C.submatrix u v) := Matrix.invertibleOfIsUnitDet _ hM
  rw [hblk, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, Matrix.det_unique (n := Fin 1)]
  congr 1
  simp only [Matrix.sub_apply, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [Matrix.submatrix_apply]

lemma exists_max_minor {n : ℕ} (C : Matrix (Fin n) (Fin n) (ZMod 3)) :
    ∃ (r : ℕ) (u v : Fin r → Fin n), Function.Injective u ∧ Function.Injective v ∧
      (∀ a b, u a ≠ v b) ∧ IsUnit (C.submatrix u v).det ∧
      ∀ (u' v' : Fin (r+1) → Fin n), Function.Injective u' → Function.Injective v' →
        (∀ a b, u' a ≠ v' b) → ¬ IsUnit (C.submatrix u' v').det := by
  classical
  let P : ℕ → Prop := fun r => ∃ (u v : Fin r → Fin n), Function.Injective u ∧
    Function.Injective v ∧ (∀ a b, u a ≠ v b) ∧ IsUnit (C.submatrix u v).det
  have hP0 : P 0 := ⟨Fin.elim0, Fin.elim0, fun a => a.elim0, fun a => a.elim0,
    fun a => a.elim0, by simp⟩
  have hbound : ∀ r, P r → r ≤ n := by
    rintro r ⟨u, v, hu, -, -, -⟩
    simpa using Fintype.card_le_of_injective u hu
  obtain ⟨u, v, hu, hv, huv, hdet⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le n) hP0
  refine ⟨Nat.findGreatest P n, u, v, hu, hv, huv, hdet, ?_⟩
  intro u' v' hu' hv' huv' hdet'
  have h1 : P (Nat.findGreatest P n + 1) := ⟨u', v', hu', hv', huv', hdet'⟩
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (hbound _ h1) h1

lemma schur_zero {n r : ℕ} (C : Matrix (Fin n) (Fin n) (ZMod 3)) (u v : Fin r → Fin n)
    (hu : Function.Injective u) (hv : Function.Injective v) (huv : ∀ a b, u a ≠ v b)
    (hM : IsUnit (C.submatrix u v).det)
    (hmax : ∀ (u' v' : Fin (r+1) → Fin n), Function.Injective u' → Function.Injective v' →
        (∀ a b, u' a ≠ v' b) → ¬ IsUnit (C.submatrix u' v').det)
    (i j : Fin n) (hiu : ∀ a, u a ≠ i) (hiv : ∀ a, v a ≠ i) (hju : ∀ a, u a ≠ j)
    (hjv : ∀ a, v a ≠ j) (hij : i ≠ j) :
    C i j = ∑ a, ∑ b, C i (v a) * (C.submatrix u v)⁻¹ a b * C (u b) j := by
  set U : Fin r ⊕ Fin 1 → Fin n := Sum.elim u (fun _ => i) with hUdef
  set V : Fin r ⊕ Fin 1 → Fin n := Sum.elim v (fun _ => j) with hVdef
  have hU : Function.Injective U :=
    Function.Injective.sumElim hu (fun a b _ => Subsingleton.elim a b) (fun a _ => hiu a)
  have hV : Function.Injective V :=
    Function.Injective.sumElim hv (fun a b _ => Subsingleton.elim a b) (fun a _ => hjv a)
  have hUV : ∀ s t, U s ≠ V t := by
    rintro (a|a) (b|b)
    · exact huv a b
    · exact hju a
    · exact fun h => hiv b h.symm
    · exact hij
  let e : Fin (r + 1) ≃ Fin r ⊕ Fin 1 := finSumFinEquiv.symm
  have hnot := hmax (U ∘ e) (V ∘ e) (hU.comp e.injective) (hV.comp e.injective)
    (fun a b => hUV (e a) (e b))
  rw [← Matrix.submatrix_submatrix, Matrix.det_submatrix_equiv_self, isUnit_iff_ne_zero,
    not_not, hUdef, hVdef, schur_det C u v i j hM] at hnot
  have hM0 : (C.submatrix u v).det ≠ 0 := hM.ne_zero
  have := (mul_eq_zero.mp hnot).resolve_left hM0
  exact sub_eq_zero.mp this

/-- indicator of the range of `u` -/
def chi {n r : ℕ} (u : Fin r → Fin n) (j : Fin n) : ZMod 3 :=
  if ∃ b, u b = j then 1 else 0

lemma chi_self {n r : ℕ} (u : Fin r → Fin n) (b : Fin r) : chi u (u b) = 1 :=
  if_pos ⟨b, rfl⟩

lemma chi_not {n r : ℕ} (u : Fin r → Fin n) {j : Fin n} (h : ∀ b, u b ≠ j) : chi u j = 0 :=
  if_neg (fun ⟨b, hb⟩ => h b hb)

lemma sum_chi {n r : ℕ} (u : Fin r → Fin n) (hu : Function.Injective u) (f : Fin n → ZMod 3) :
    ∑ i, chi u i * f i = ∑ b, f (u b) := by
  classical
  simp only [chi, ite_mul, one_mul, zero_mul]
  have hm : ∑ b, f (u b) = ∑ i ∈ Finset.univ.map ⟨u, hu⟩, f i := by
    rw [Finset.sum_map]; rfl
  rw [← Finset.sum_filter, hm]
  congr 1
  ext i
  simp [Finset.mem_map, Finset.mem_filter]

lemma notin_of_chiK {n r : ℕ} {u v : Fin r → Fin n} (huv : ∀ a b, u a ≠ v b) {i : Fin n}
    (h : 1 - chi u i - chi v i ≠ 0) : (∀ a, u a ≠ i) ∧ (∀ a, v a ≠ i) := by
  constructor
  · intro a hai
    subst hai
    apply h
    rw [chi_self, chi_not v (fun b hb => huv a b hb.symm)]
    decide
  · intro a hai
    subst hai
    apply h
    rw [chi_self, chi_not u (fun b hb => huv b a hb)]
    decide

lemma quad_decomp {n r : ℕ} (C : Matrix (Fin n) (Fin n) (ZMod 3))
    (N : Matrix (Fin r) (Fin r) (ZMod 3))
    (u v : Fin r → Fin n) (hu : Function.Injective u) (hv : Function.Injective v)
    (huv : ∀ a b, u a ≠ v b)
    (hsymm : ∀ i j, C i j = C j i) (hdiag : ∀ i, C i i = 0)
    (hschur : ∀ i j, (∀ a, u a ≠ i) → (∀ a, v a ≠ i) → (∀ a, u a ≠ j) → (∀ a, v a ≠ j) →
      i ≠ j → C i j = ∑ a, ∑ b, C i (v a) * N a b * C (u b) j)
    {x : Fin n → ZMod 3} (hx : x ∈ signCube n) :
    ∑ i, ∑ j, C i j * x i * x j =
      ∑ b, x (u b) * ∑ j, C (u b) j * (2 - chi u j) * x j +
      ∑ a, x (v a) * ∑ j, C (v a) j * (2 - 2 * chi u j - chi v j) * x j +
      ∑ a, (∑ i, (1 - chi u i - chi v i) * C i (v a) * x i) *
        (∑ j, (∑ b, N a b * C (u b) j) * (1 - chi u j - chi v j) * x j) -
      ∑ i, (1 - chi u i - chi v i) ^ 2 * ∑ a, ∑ b, C i (v a) * N a b * C (u b) i := by
  set y : Fin n → ZMod 3 := fun i => chi u i * x i with hy
  set z : Fin n → ZMod 3 := fun i => chi v i * x i with hz
  set w : Fin n → ZMod 3 := fun i => (1 - chi u i - chi v i) * x i with hw
  -- symmetric splitting
  have hsym : ∑ i, ∑ j, C i j * x i * x j =
      ∑ i, ∑ j, C i j * y i * (2 * x j - y j) +
      ∑ i, ∑ j, C i j * z i * (2 * x j - 2 * y j - z j) +
      ∑ i, ∑ j, C i j * w i * w j := by
    set A : Fin n → Fin n → ZMod 3 := fun i j => x i * y j + x i * z j + z i * y j with hA
    have hpt : ∀ i j, C i j * x i * x j = C i j * y i * (2 * x j - y j) +
        C i j * z i * (2 * x j - 2 * y j - z j) + C i j * w i * w j +
        (C i j * A i j - C i j * A j i) := by
      intro i j; simp only [hy, hz, hw, hA]; ring
    have hAs : ∑ i, ∑ j, C i j * A j i = ∑ i, ∑ j, C i j * A i j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by rw [hsymm j i]))
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hAs]; ring
  have h3 : ∑ i, ∑ j, C i j * y i * (2 * x j - y j) =
      ∑ b, x (u b) * ∑ j, C (u b) j * (2 - chi u j) * x j := by
    have : ∀ i, ∑ j, C i j * y i * (2 * x j - y j) =
        chi u i * (x i * ∑ j, C i j * (2 - chi u j) * x j) := by
      intro i; rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hy]; ring
    simp only [this]; exact sum_chi u hu _
  have h4 : ∑ i, ∑ j, C i j * z i * (2 * x j - 2 * y j - z j) =
      ∑ a, x (v a) * ∑ j, C (v a) j * (2 - 2 * chi u j - chi v j) * x j := by
    have : ∀ i, ∑ j, C i j * z i * (2 * x j - 2 * y j - z j) =
        chi v i * (x i * ∑ j, C i j * (2 - 2 * chi u j - chi v j) * x j) := by
      intro i; rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hy, hz]; ring
    simp only [this]; exact sum_chi v hv _
  have h5 : ∑ i, ∑ j, C i j * w i * w j =
      ∑ a, (∑ i, (1 - chi u i - chi v i) * C i (v a) * x i) *
        (∑ j, (∑ b, N a b * C (u b) j) * (1 - chi u j - chi v j) * x j) -
      ∑ i, (1 - chi u i - chi v i) ^ 2 * ∑ a, ∑ b, C i (v a) * N a b * C (u b) i := by
    have hpt : ∀ i j, C i j * w i * w j =
        (∑ a, ∑ b, C i (v a) * N a b * C (u b) j) * w i * w j -
        (if i = j then (∑ a, ∑ b, C i (v a) * N a b * C (u b) i) * w i * w i else 0) := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp [hdiag]
      · rw [if_neg hij, sub_zero]
        by_cases hwi : (1 - chi u i - chi v i) = 0
        · simp [hw, hwi]
        by_cases hwj : (1 - chi u j - chi v j) = 0
        · simp [hw, hwj]
        obtain ⟨hiu, hiv⟩ := notin_of_chiK huv hwi
        obtain ⟨hju, hjv⟩ := notin_of_chiK huv hwj
        rw [hschur i j hiu hiv hju hjv hij]
    have hT : ∑ i, ∑ j, (∑ a, ∑ b, C i (v a) * N a b * C (u b) j) * w i * w j =
        ∑ a, (∑ i, (1 - chi u i - chi v i) * C i (v a) * x i) *
          (∑ j, (∑ b, N a b * C (u b) j) * (1 - chi u j - chi v j) * x j) := by
      calc ∑ i, ∑ j, (∑ a, ∑ b, C i (v a) * N a b * C (u b) j) * w i * w j
          = ∑ i, ∑ j, ∑ a, ∑ b, C i (v a) * N a b * C (u b) j * w i * w j := by
            simp only [Finset.sum_mul]
        _ = ∑ i, ∑ a, ∑ j, ∑ b, C i (v a) * N a b * C (u b) j * w i * w j :=
            Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
        _ = ∑ a, ∑ i, ∑ j, ∑ b, C i (v a) * N a b * C (u b) j * w i * w j := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl (fun a _ => ?_)
            rw [Finset.sum_mul_sum]
            refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
            rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun b _ => ?_)
            simp only [hw]; ring
    have hD : ∑ i, ∑ j, (if i = j then (∑ a, ∑ b, C i (v a) * N a b * C (u b) i) * w i * w i
        else 0) = ∑ i, (1 - chi u i - chi v i) ^ 2 * ∑ a, ∑ b, C i (v a) * N a b * C (u b) i := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, if_true, hw]
      have := sq_cube hx i
      linear_combination ((1 - chi u i - chi v i) ^ 2 *
        ∑ a, ∑ b, C i (v a) * N a b * C (u b) i) * this
    simp only [hpt, Finset.sum_sub_distrib]
    rw [hT, hD]
  rw [hsym, h3, h4, h5]
  ring

end P2M_093b703c

open P2M_093b703c in
theorem solution {n : ℕ} (Q : MvPolynomial (Fin n) (ZMod 3)) (hQ : Q.totalDegree ≤ 2) :
    ∃ (r : ℕ) (u v : Fin r → Fin n),
      Function.Injective u ∧ Function.Injective v ∧ (∀ a b, u a ≠ v b) ∧
      IsUnit ((offDiag Q).submatrix u v).det ∧
      ∃ m ≤ 3 * r + 1, ∃ A B : Fin m → AffineForm n,
        ∀ x ∈ signCube n,
          MvPolynomial.eval x Q = ∑ l, AffineForm.eval (A l) x * AffineForm.eval (B l) x := by
  classical
  obtain ⟨r, u, v, hu, hv, huv, hM, hmax⟩ := exists_max_minor (offDiag Q)
  refine ⟨r, u, v, hu, hv, huv, hM, r + r + r + 1, by omega, ?_⟩
  have hsymm : ∀ i j, offDiag Q i j = offDiag Q j i := by
    intro i j
    by_cases h : i = j
    · subst h; rfl
    · simp only [offDiag, if_neg h, if_neg (Ne.symm h), add_comm]
  have hdiag : ∀ i, offDiag Q i i = 0 := by intro i; simp [offDiag]
  have hschur := fun i j hiu hiv hju hjv hij =>
    schur_zero (offDiag Q) u v hu hv huv hM hmax i j hiu hiv hju hjv hij
  let N := ((offDiag Q).submatrix u v)⁻¹
  let κ₀ : ZMod 3 := ∑ i, (1 - chi u i - chi v i) ^ 2 *
    ∑ a, ∑ b, offDiag Q i (v a) * N a b * offDiag Q (u b) i
  let A1 : Fin r → AffineForm n := fun b => (0, fun j => if j = u b then 2 else 0)
  let B1 : Fin r → AffineForm n := fun b => (0, fun j => offDiag Q (u b) j * (2 - chi u j))
  let A2 : Fin r → AffineForm n := fun a => (0, fun j => if j = v a then 2 else 0)
  let B2 : Fin r → AffineForm n := fun a =>
    (0, fun j => offDiag Q (v a) j * (2 - 2 * chi u j - chi v j))
  let A3 : Fin r → AffineForm n := fun a =>
    (0, fun i => 2 * ((1 - chi u i - chi v i) * offDiag Q i (v a)))
  let B3 : Fin r → AffineForm n := fun a =>
    (0, fun j => (∑ b, N a b * offDiag Q (u b) j) * (1 - chi u j - chi v j))
  let A4 : Fin 1 → AffineForm n := fun _ =>
    (Q.coeff 0 + ∑ i, Q.coeff (Finsupp.single i 2) - 2 * κ₀,
      fun i => Q.coeff (Finsupp.single i 1))
  let B4 : Fin 1 → AffineForm n := fun _ => (1, 0)
  refine ⟨Fin.append (Fin.append (Fin.append A1 A2) A3) A4,
    Fin.append (Fin.append (Fin.append B1 B2) B3) B4, ?_⟩
  intro x hx
  have e1 : ∀ b, AffineForm.eval (A1 b) x * AffineForm.eval (B1 b) x =
      2 * (x (u b) * ∑ j, offDiag Q (u b) j * (2 - chi u j) * x j) := by
    intro b
    simp only [A1, B1, AffineForm.eval, zero_add, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    ring
  have e2 : ∀ a, AffineForm.eval (A2 a) x * AffineForm.eval (B2 a) x =
      2 * (x (v a) * ∑ j, offDiag Q (v a) j * (2 - 2 * chi u j - chi v j) * x j) := by
    intro a
    simp only [A2, B2, AffineForm.eval, zero_add, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    ring
  have e3 : ∀ a, AffineForm.eval (A3 a) x * AffineForm.eval (B3 a) x =
      2 * ((∑ i, (1 - chi u i - chi v i) * offDiag Q i (v a) * x i) *
        (∑ j, (∑ b, N a b * offDiag Q (u b) j) * (1 - chi u j - chi v j) * x j)) := by
    intro a
    simp only [A3, B3, AffineForm.eval, zero_add]
    have : ∑ i, 2 * ((1 - chi u i - chi v i) * offDiag Q i (v a)) * x i =
        2 * ∑ i, (1 - chi u i - chi v i) * offDiag Q i (v a) * x i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [this]; ring
  have e4 : ∀ t : Fin 1, AffineForm.eval (A4 t) x * AffineForm.eval (B4 t) x =
      Q.coeff 0 + ∑ i, Q.coeff (Finsupp.single i 2) - 2 * κ₀ +
        ∑ i, Q.coeff (Finsupp.single i 1) * x i := by
    intro t
    simp [A4, B4, AffineForm.eval]
  rw [eval_cube Q hQ hx, quad_decomp (offDiag Q) N u v hu hv huv hsymm hdiag hschur hx]
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, e1, e2, e3, e4,
    Fin.sum_univ_one, ← Finset.mul_sum]
  ring
