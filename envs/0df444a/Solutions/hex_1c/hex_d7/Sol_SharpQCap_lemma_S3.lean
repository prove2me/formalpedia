-- Prove2me | solution 1 for SharpQCap.lemma_S3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:43:58.138438+00:00
-- url     : https://prove2.me/submissions/ef9a3bdf-9dc5-4159-a880-12229c93dabb

import Mathlib
import Definitions.hex_4c.hex_de.Def_SharpQCap_Boolean
import Theorems.hex_0f.hex_72.Thm_SharpQCap_claim_S3

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Matrix

namespace SharpQCap
namespace S3

section Chars

variable {n : ℕ}

/-- the character `x ↦ (-1)^{e·x}` -/
def chi (e x : Fin n → Bool) : ℝ := ∏ i, if (e i && x i) = true then -1 else 1

def bxor (x y : Fin n → Bool) : Fin n → Bool := fun i => xor (x i) (y i)

def zero : Fin n → Bool := fun _ => false

lemma neg_one_pow_dot (e x : Fin n → Bool) : (-1 : ℝ) ^ dotBool e x = chi e x := by
  unfold dotBool chi
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 2
  ext i
  simp [Bool.and_eq_true]

lemma chi_symm (e x : Fin n → Bool) : chi e x = chi x e := by
  unfold chi
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Bool.and_comm]

lemma chi_xor (e x y : Fin n → Bool) : chi e (bxor x y) = chi e x * chi e y := by
  unfold chi bxor
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  cases e i <;> cases x i <;> cases y i <;> norm_num

lemma chi_xor_left (e f x : Fin n → Bool) : chi (bxor e f) x = chi e x * chi f x := by
  rw [chi_symm, chi_xor, chi_symm x e, chi_symm x f]

lemma chi_sq (e x : Fin n → Bool) : chi e x * chi e x = 1 := by
  unfold chi
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  split_ifs <;> norm_num

lemma chi_zero (e : Fin n → Bool) : chi e zero = 1 := by
  unfold chi zero
  apply Finset.prod_eq_one
  intro i _
  simp

lemma sum_chi (e : Fin n → Bool) : ∑ x, chi e x = if e = zero then (2 : ℝ) ^ n else 0 := by
  unfold chi
  rw [← Fintype.prod_sum (fun i b => if (e i && b) = true then (-1 : ℝ) else 1)]
  have h1 : ∀ i, ∑ b : Bool, (if (e i && b) = true then (-1 : ℝ) else 1) =
      if e i = true then 0 else 2 := by
    intro i
    rw [Fintype.sum_bool]
    cases e i <;> norm_num
  simp only [h1]
  by_cases he : e = zero
  · rw [if_pos he]
    subst he
    simp [zero]
  · rw [if_neg he]
    have : ∃ i, e i = true := by
      by_contra h
      push Not at h
      apply he
      funext i
      simpa [zero] using h i
    obtain ⟨i, hi⟩ := this
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [if_pos hi]

lemma bxor_eq_zero (x y : Fin n → Bool) : bxor x y = zero ↔ x = y := by
  constructor
  · intro h
    funext i
    have := congrFun h i
    simp only [bxor, zero] at this
    cases hx : x i <;> cases hy : y i <;> simp_all
  · intro h
    subst h
    funext i
    simp [bxor, zero]

/-- orthogonality of characters -/
lemma sum_chi_mul (x y : Fin n → Bool) :
    ∑ e, chi e x * chi e y = if x = y then (2 : ℝ) ^ n else 0 := by
  have : ∀ e, chi e x * chi e y = chi (bxor x y) e := by
    intro e
    rw [← chi_xor, chi_symm]
  simp only [this, sum_chi, bxor_eq_zero]

/-- inversion formula -/
lemma inversion (q : (Fin n → Bool) → ℝ) (z : Fin n → Bool) :
    ∑ e, hadamard q e * chi e z = q z := by
  simp only [hadamard, neg_one_pow_dot, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ x, ∑ e, (2 : ℝ) ^ (-(n : ℝ)) * (q x * chi e x) * chi e z =
      (2 : ℝ) ^ (-(n : ℝ)) * q x * ∑ e, chi e x * chi e z := by
    intro x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    ring
  simp only [this, sum_chi_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
  field_simp

/-- Parseval (bilinear) -/
lemma parseval (f g : (Fin n → Bool) → ℝ) :
    ∑ z, (∑ x, f x * chi z x) * (∑ y, g y * chi z y) = (2 : ℝ) ^ n * ∑ x, f x * g x := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  have h1 : ∑ z, ∑ y, ∑ x, f x * chi z x * (g y * chi z y) =
      ∑ x, ∑ y, f x * g y * ∑ z, chi z x * chi z y := by
    rw [Finset.sum_comm]
    rw [show (∑ y, ∑ z, ∑ x, f x * chi z x * (g y * chi z y)) =
        ∑ y, ∑ x, ∑ z, f x * chi z x * (g y * chi z y) from
      Finset.sum_congr rfl (fun y _ => Finset.sum_comm)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    ring
  rw [h1]
  simp only [sum_chi_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  ring

end Chars

section Wmat

variable {n : ℕ}

def comp (x y : Fin n → Bool) : Fin n → Bool := fun i => !(xor (x i) (y i))

def ones : Fin n → Bool := fun _ => true

lemma comp_eq (x y : Fin n → Bool) : comp x y = bxor ones (bxor x y) := by
  funext i
  simp only [comp, bxor, ones]
  cases x i <;> cases y i <;> rfl

lemma comp_symm (x y : Fin n → Bool) : comp x y = comp y x := by
  funext i
  simp only [comp]
  cases x i <;> cases y i <;> rfl

lemma comp_invol (x e : Fin n → Bool) : comp x (comp x e) = e := by
  funext i
  simp only [comp]
  cases x i <;> cases e i <;> rfl

/-- reindexing `y ↦ 1 ⊕ x ⊕ y` -/
lemma sum_comp (x : Fin n → Bool) (F : (Fin n → Bool) → ℝ) : ∑ y, F (comp x y) = ∑ e, F e := by
  let σ : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := comp x, invFun := comp x, left_inv := comp_invol x, right_inv := comp_invol x }
  exact Fintype.sum_equiv σ _ _ (fun y => rfl)

lemma weight_comp (x y : Fin n → Bool) : weight (comp x y) = agree x y := by
  unfold weight agree
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, comp]
  cases hx : x i <;> cases hy : y i <;> simp [hx, hy]

noncomputable def Wq (q : (Fin n → Bool) → ℝ) : Matrix (Fin n → Bool) (Fin n → Bool) ℝ :=
  Matrix.of fun x y => hadamard q (comp x y)

lemma Wq_symm (q : (Fin n → Bool) → ℝ) : (Wq q).IsSymm := by
  ext x y
  simp [Wq, Matrix.transpose_apply, comp_symm]

lemma Wq_one (q : (Fin n → Bool) → ℝ) (hq0 : q zero = 1) :
    Wq q *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 := by
  funext x
  simp only [Matrix.mulVec, dotProduct, Wq, Matrix.of_apply, mul_one]
  rw [sum_comp x (hadamard q)]
  have := inversion q zero
  simp only [chi_zero, mul_one] at this
  rw [this, hq0]

lemma Wq_supp (q : (Fin n → Bool) → ℝ) (t : ℕ) (hq : IsMultilinearDegLE q t) (x y : Fin n → Bool)
    (h : Wq q x y ≠ 0) : agree x y ≤ t := by
  by_contra h'
  push Not at h'
  apply h
  simp only [Wq, Matrix.of_apply]
  exact claim_S3 n t q hq (comp x y) (by rw [weight_comp]; exact h')

lemma Wq_eig (q : (Fin n → Bool) → ℝ) (z x : Fin n → Bool) :
    ∑ y, Wq q x y * chi z y = chi z ones * chi z x * q z := by
  simp only [Wq, Matrix.of_apply]
  have h1 : ∀ y, hadamard q (comp x y) * chi z y =
      hadamard q (comp x y) * chi z (comp x (comp x y)) := by
    intro y
    rw [comp_invol]
  rw [Finset.sum_congr rfl (fun y _ => h1 y)]
  rw [sum_comp x (fun e => hadamard q e * chi z (comp x e))]
  have h2 : ∀ e, hadamard q e * chi z (comp x e) =
      chi z ones * chi z x * (hadamard q e * chi e z) := by
    intro e
    rw [comp_eq, chi_xor, chi_xor, chi_symm z e]
    ring
  rw [Finset.sum_congr rfl (fun e _ => h2 e), ← Finset.mul_sum, inversion]

lemma U_eig (z x : Fin n → Bool) :
    ∑ y, Umat n x y * chi z y = (if z = zero then 1 else 0) * chi z x := by
  simp only [Umat, Matrix.of_apply, ← Finset.mul_sum, sum_chi]
  by_cases hz : z = zero
  · subst hz
    rw [if_pos rfl, if_pos rfl, chi_symm, chi_zero, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    field_simp
  · rw [if_neg hz, if_neg hz]
    simp

end Wmat

section Bounds

variable {n : ℕ}

lemma two_pow_ne : (2 : ℝ) ^ n ≠ 0 := by positivity

lemma rpow_neg_n : (2 : ℝ) ^ (-(n : ℝ)) = ((2 : ℝ) ^ n)⁻¹ := by
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]

lemma vec_expand (v : (Fin n → Bool) → ℝ) (y : Fin n → Bool) :
    v y = (2 : ℝ) ^ (-(n : ℝ)) * ∑ z, (∑ y', v y' * chi z y') * chi z y := by
  have h : ∑ z, (∑ y', v y' * chi z y') * chi z y = (2 : ℝ) ^ n * v y := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    have : ∀ y', ∑ z, v y' * chi z y' * chi z y = v y' * ∑ z, chi z y' * chi z y := by
      intro y'
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      ring
    simp only [this, sum_chi_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  rw [h, rpow_neg_n]
  field_simp

/-- the eigenvalues of `W − U` -/
noncomputable def mu (q : (Fin n → Bool) → ℝ) (z : Fin n → Bool) : ℝ :=
  chi z ones * q z - (if z = zero then 1 else 0)

lemma D_apply (q v : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    ((Wq q - Umat n) *ᵥ v) x =
      (2 : ℝ) ^ (-(n : ℝ)) * ∑ z, ((∑ y', v y' * chi z y') * mu q z) * chi z x := by
  set vh : (Fin n → Bool) → ℝ := fun z => ∑ y', v y' * chi z y' with hvh
  have h1 : ((Wq q - Umat n) *ᵥ v) x = ∑ y, (Wq q x y - Umat n x y) *
      ((2 : ℝ) ^ (-(n : ℝ)) * ∑ z, vh z * chi z y) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [hvh, ← vec_expand]
  rw [h1]
  have h2 : ∀ z, ∑ y, (Wq q x y - Umat n x y) * chi z y = mu q z * chi z x := by
    intro z
    simp only [sub_mul, Finset.sum_sub_distrib, Wq_eig, U_eig, mu]
    ring
  have h3 : ∀ y, (Wq q x y - Umat n x y) * ((2 : ℝ) ^ (-(n : ℝ)) * ∑ z, vh z * chi z y) =
      ∑ z, (2 : ℝ) ^ (-(n : ℝ)) * vh z * ((Wq q x y - Umat n x y) * chi z y) := by
    intro y
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    ring
  rw [Finset.sum_congr rfl (fun y _ => h3 y), Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [← Finset.mul_sum, h2]
  ring

lemma nsq_D (q v : (Fin n → Bool) → ℝ) :
    ∑ x, ((Wq q - Umat n) *ᵥ v) x ^ 2 =
      (2 : ℝ) ^ (-(n : ℝ)) * ∑ z, ((∑ y', v y' * chi z y') * mu q z) ^ 2 := by
  simp only [D_apply]
  set a : (Fin n → Bool) → ℝ := fun z => (∑ y', v y' * chi z y') * mu q z with ha
  have hp := parseval a a
  have h1 : ∀ x, ((2 : ℝ) ^ (-(n : ℝ)) * ∑ z, a z * chi z x) ^ 2 =
      ((2 : ℝ) ^ (-(n : ℝ))) ^ 2 * ((∑ z, a z * chi x z) * (∑ z, a z * chi x z)) := by
    intro x
    simp only [chi_symm x]
    ring
  simp only [ha] at h1 hp
  rw [Finset.sum_congr rfl (fun x _ => h1 x), ← Finset.mul_sum, hp, rpow_neg_n]
  have : ∀ z, ((∑ y', v y' * chi z y') * mu q z) * ((∑ y', v y' * chi z y') * mu q z) =
      ((∑ y', v y' * chi z y') * mu q z) ^ 2 := fun z => by ring
  simp only [this]
  field_simp

lemma nsq_v (v : (Fin n → Bool) → ℝ) :
    ∑ z, (∑ y', v y' * chi z y') ^ 2 = (2 : ℝ) ^ n * ∑ x, v x ^ 2 := by
  have hp := parseval v v
  simp only [← sq] at hp
  rw [hp]

lemma D_bound (q v : (Fin n → Bool) → ℝ) (c : ℝ) (hμ : ∀ z, |mu q z| ≤ c) :
    ∑ x, ((Wq q - Umat n) *ᵥ v) x ^ 2 ≤ c ^ 2 * ∑ x, v x ^ 2 := by
  rw [nsq_D]
  have h1 : ∀ z, ((∑ y', v y' * chi z y') * mu q z) ^ 2 ≤ c ^ 2 * (∑ y', v y' * chi z y') ^ 2 := by
    intro z
    rw [mul_pow, mul_comm]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hμ z) 2
  calc (2 : ℝ) ^ (-(n : ℝ)) * ∑ z, ((∑ y', v y' * chi z y') * mu q z) ^ 2
      ≤ (2 : ℝ) ^ (-(n : ℝ)) * ∑ z, c ^ 2 * (∑ y', v y' * chi z y') ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun z _ => h1 z)) (by positivity)
    _ = c ^ 2 * ∑ x, v x ^ 2 := by
        rw [← Finset.mul_sum, nsq_v, rpow_neg_n]
        field_simp

lemma opNorm_D (q : (Fin n → Bool) → ℝ) (c : ℝ) (hc : 0 ≤ c) (hμ : ∀ z, |mu q z| ≤ c) :
    opNormR (Wq q - Umat n) ≤ c := by
  unfold opNormR
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro w
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  have h1 : ∀ i, ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (Wq q - Umat n) w) i‖ ^ 2 =
      ((Wq q - Umat n) *ᵥ w.ofLp) i ^ 2 := by
    intro i
    rw [Real.norm_eq_abs, sq_abs]
    rfl
  have h2 : ∀ i, ‖w i‖ ^ 2 = w.ofLp i ^ 2 := by
    intro i
    rw [Real.norm_eq_abs, sq_abs]
  simp only [h1, h2]
  have hb := D_bound q w.ofLp c hμ
  calc Real.sqrt (∑ x, ((Wq q - Umat n) *ᵥ w.ofLp) x ^ 2)
      ≤ Real.sqrt (c ^ 2 * ∑ x, w.ofLp x ^ 2) := Real.sqrt_le_sqrt hb
    _ = c * Real.sqrt (∑ x, w.ofLp x ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

lemma hadamard_eq (q : (Fin n → Bool) → ℝ) (e : Fin n → Bool) :
    hadamard q e = (2 : ℝ) ^ (-(n : ℝ)) * ∑ x, q x * chi e x := by
  simp only [hadamard, neg_one_pow_dot]

lemma hadamard_sq_sum (q : (Fin n → Bool) → ℝ) :
    ∑ e, hadamard q e ^ 2 = (2 : ℝ) ^ (-(n : ℝ)) * ∑ x, q x ^ 2 := by
  simp only [hadamard_eq, mul_pow]
  rw [← Finset.mul_sum, nsq_v, rpow_neg_n]
  field_simp

lemma card_weight_eq (j : ℕ) :
    (Finset.univ.filter fun e : Fin n → Bool => weight e = j).card = n.choose j := by
  have h : (Finset.univ.filter fun e : Fin n → Bool => weight e = j).card =
      (Finset.powersetCard j (Finset.univ : Finset (Fin n))).card := by
    apply Finset.card_bij (fun e _ => Finset.univ.filter (fun i => e i = true))
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, he⟩
    · intro e1 _ e2 _ h
      funext i
      have := congrArg (fun s => i ∈ s) h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] at this
      cases h1 : e1 i <;> cases h2 : e2 i <;> simp_all
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      have hfs : (Finset.univ.filter fun i => decide (i ∈ s) = true) = s := by
        ext i
        simp
      refine ⟨fun i => decide (i ∈ s), ?_, hfs⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      unfold weight
      rw [hfs, hs.2]
  rw [h, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma card_weight_le (t : ℕ) :
    ((Finset.univ.filter fun e : Fin n → Bool => weight e ≤ t).card : ℝ) =
      ∑ j ∈ Finset.range (t + 1), (n.choose j : ℝ) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := weight) (t := Finset.range (t + 1))]
  · push_cast
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [Finset.mem_range] at hj
    rw [← card_weight_eq j, Finset.filter_filter]
    refine congrArg (fun s : Finset (Fin n → Bool) => (s.card : ℝ))
      (Finset.filter_congr (p := fun e => weight e ≤ t ∧ weight e = j)
      (q := fun e => weight e = j) (s := Finset.univ) (fun e _ => ?_))
    constructor
    · rintro ⟨_, h⟩
      exact h
    · intro h
      exact ⟨by omega, h⟩
  · intro e he
    rw [Finset.mem_coe, Finset.mem_filter] at he
    rw [Finset.mem_coe, Finset.mem_range]
    have := he.2
    omega

end Bounds

section Main

lemma abs_chi {n : ℕ} (e x : Fin n → Bool) : |chi e x| = 1 := by
  unfold chi
  rw [Finset.abs_prod]
  apply Finset.prod_eq_one
  intro i _
  split_ifs <;> norm_num

lemma chi_zero_left {n : ℕ} (x : Fin n → Bool) : chi zero x = 1 := by
  rw [chi_symm, chi_zero]

theorem main_S3 (C : ℝ) (hC : IsNORApproxConst C) (n t : ℕ)
    (ht₁ : 4 * C * Real.sqrt n ≤ t) (ht₂ : (t : ℝ) ≤ n / 2) :
    ∃ W : Matrix (Fin n → Bool) (Fin n → Bool) ℝ, W.IsSymm ∧
      W *ᵥ (fun _ => (1 : ℝ)) = (fun _ => 1) ∧
      (∀ x y, W x y ≠ 0 → agree x y ≤ t) ∧
      opNormR (W - Umat n) ≤ 2 * Real.exp (-((1 / (4 * C ^ 2)) * (t : ℝ) ^ 2 / n)) ∧
      ∀ x, ∑ y, |W x y| ≤
        (∑ j ∈ Finset.range (t + 1), (n.choose j : ℝ)) ^ ((1 : ℝ) / 2) := by
  obtain ⟨hC1, hCapp⟩ := hC
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · subst hn0
    have hsum : ∑ j ∈ Finset.range (t + 1), ((Nat.choose 0 j : ℕ) : ℝ) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj
        rw [Nat.choose_eq_zero_of_lt (by omega)]
        simp
      · simp
    have hUm : (1 : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℝ) - Umat 0 = 0 := by
      ext x y
      have : x = y := Subsingleton.elim x y
      subst this
      simp [Umat]
    refine ⟨1, Matrix.isSymm_one, Matrix.one_mulVec _, fun x y _ => ?_, ?_, fun x => ?_⟩
    · simp [agree]
    · rw [hUm]
      unfold opNormR
      rw [map_zero, norm_zero]
      positivity
    · rw [hsum, Real.one_rpow]
      rw [Fintype.sum_unique, Matrix.one_apply]
      split_ifs <;> simp
  · have hn : (0 : ℝ) < n := by exact_mod_cast hnpos
    have hC0 : 0 < C := by linarith
    set X := (1 / (4 * C ^ 2)) * (t : ℝ) ^ 2 / n with hX
    set ε := Real.exp (-X) with hε
    have hsq : (4 * C * Real.sqrt n) ^ 2 = 16 * C ^ 2 * n := by
      rw [mul_pow, Real.sq_sqrt hn.le]
      ring
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have hX4 : 4 ≤ X := by
      have h1 : 16 * C ^ 2 * n ≤ (t : ℝ) ^ 2 := by
        rw [← hsq]
        exact pow_le_pow_left₀ (by positivity) ht₁ 2
      rw [hX, le_div_iff₀ hn]
      have : (0 : ℝ) < 4 * C ^ 2 := by positivity
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ this]
      nlinarith
    have hXn : X ≤ n / 16 := by
      have h1 : (t : ℝ) ^ 2 ≤ (n / 2) ^ 2 := pow_le_pow_left₀ ht0 ht₂ 2
      rw [hX, div_le_iff₀ hn]
      have h2 : (1 : ℝ) ≤ C ^ 2 := by nlinarith
      have : (0 : ℝ) < 4 * C ^ 2 := by positivity
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ this]
      nlinarith
    have hε13 : ε ≤ 1 / 3 := by
      have h1 : ε ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-4) < 1 / 3 := by
        have := Real.add_one_le_exp (4 : ℝ)
        rw [Real.exp_neg]
        rw [inv_lt_comm₀ (Real.exp_pos 4) (by norm_num)]
        linarith
      linarith
    have hεpos : 0 < ε := Real.exp_pos _
    have hε2 : (2 : ℝ) ^ (-(n : ℝ)) ≤ ε := by
      rw [Real.rpow_def_of_pos (by norm_num), hε]
      apply Real.exp_le_exp.mpr
      have := Real.log_two_gt_d9
      nlinarith
    have hdeg : C * (Real.sqrt n + Real.sqrt (n * Real.log (1 / ε))) ≤ t := by
      have hlog : Real.log (1 / ε) = X := by
        rw [one_div, Real.log_inv, hε, Real.log_exp, neg_neg]
      rw [hlog]
      have hnX : (n : ℝ) * X = ((t : ℝ) / (2 * C)) ^ 2 := by
        rw [hX]
        field_simp
        ring
      rw [hnX, Real.sqrt_sq (by positivity)]
      have h1 : C * Real.sqrt n ≤ t / 4 := by linarith
      have : C * ((t : ℝ) / (2 * C)) = t / 2 := by
        field_simp
      nlinarith
    obtain ⟨p, hpdeg, hpapprox⟩ := hCapp n ε hε2 hε13
    set p0 := p zero with hp0def
    have hp0 : |p0 - 1| ≤ ε := by
      have := hpapprox zero
      have hN : NOR n zero = 1 := by
        unfold NOR
        exact if_pos rfl
      rw [hN] at this
      exact this
    have hp0pos : 1 / 2 ≤ p0 := by
      have := (abs_le.mp hp0).1
      linarith
    have hp0ne : p0 ≠ 0 := by linarith
    set q : (Fin n → Bool) → ℝ := fun x => p x / p0 with hq
    have hqdeg : IsMultilinearDegLE q t := by
      obtain ⟨c, hc, hpc⟩ := hpdeg
      refine ⟨fun T => c T / p0, fun T hT => ?_, fun x => ?_⟩
      · have : c T ≠ 0 := fun h => hT (by show c T / p0 = 0; rw [h, zero_div])
        exact (hc T this).trans hdeg
      · simp only [hq, hpc x, Finset.sum_div]
        refine Finset.sum_congr rfl (fun T _ => ?_)
        ring
    have hq0 : q zero = 1 := by
      simp only [hq]
      exact div_self hp0ne
    have hqz : ∀ z, z ≠ zero → |q z| ≤ 2 * ε := by
      intro z hz
      have h1 : |p z| ≤ ε := by
        have := hpapprox z
        have hN : NOR n z = 0 := by
          unfold NOR
          rw [if_neg]
          exact hz
        rwa [hN, sub_zero] at this
      simp only [hq, abs_div, abs_of_pos (by linarith : (0 : ℝ) < p0)]
      rw [div_le_iff₀ (by linarith)]
      nlinarith [abs_nonneg (p z)]
    refine ⟨Wq q, Wq_symm q, Wq_one q hq0, fun x y h => Wq_supp q t hqdeg x y h, ?_, fun x => ?_⟩
    · apply opNorm_D q (2 * ε) (by positivity)
      intro z
      unfold mu
      by_cases hz : z = zero
      · subst hz
        rw [if_pos rfl, chi_zero_left, hq0]
        simp
        positivity
      · rw [if_neg hz, sub_zero, abs_mul, abs_chi, one_mul]
        exact hqz z hz
    · set S := Finset.univ.filter fun e : Fin n → Bool => weight e ≤ t with hS
      have h1 : ∑ y, |Wq q x y| = ∑ e ∈ S, |hadamard q e| := by
        simp only [Wq, Matrix.of_apply]
        rw [sum_comp x (fun e => |hadamard q e|)]
        rw [hS, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun e _ => ?_)
        by_cases he : weight e ≤ t
        · rw [if_pos he]
        · rw [if_neg he]
          push Not at he
          rw [claim_S3 n t q hqdeg e he, abs_zero]
      have h2 : ∑ e, hadamard q e ^ 2 ≤ 1 := by
        rw [hadamard_sq_sum]
        have h3 : ∀ x, q x ^ 2 ≤ if x = zero then 1 else 4 * ε ^ 2 := by
          intro x
          by_cases hx : x = zero
          · rw [if_pos hx, hx, hq0]
            norm_num
          · rw [if_neg hx]
            have := hqz x hx
            have h4 : q x ^ 2 = |q x| ^ 2 := (sq_abs _).symm
            rw [h4]
            nlinarith [abs_nonneg (q x)]
        have h5 : ∑ x, q x ^ 2 ≤ 1 + (2 : ℝ) ^ n * (4 * ε ^ 2) := by
          calc ∑ x, q x ^ 2 ≤ ∑ x, (if x = zero then (1 : ℝ) else 4 * ε ^ 2) :=
                Finset.sum_le_sum (fun x _ => h3 x)
            _ ≤ ∑ x, ((if x = zero then (1 : ℝ) else 0) + 4 * ε ^ 2) := by
                apply Finset.sum_le_sum
                intro x _
                split_ifs <;> nlinarith [sq_nonneg ε]
            _ = 1 + (2 : ℝ) ^ n * (4 * ε ^ 2) := by
                rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _),
                  Finset.sum_const, Finset.card_univ]
                simp [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        have h6 : (2 : ℝ) ^ (-(n : ℝ)) ≤ 1 / 2 := by
          rw [rpow_neg_n]
          have : (2 : ℝ) ≤ 2 ^ n := by
            calc (2 : ℝ) = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hnpos
          rw [inv_le_comm₀ (by positivity) (by norm_num)]
          linarith
        have h7 : (2 : ℝ) ^ (-(n : ℝ)) * (1 + (2 : ℝ) ^ n * (4 * ε ^ 2)) =
            (2 : ℝ) ^ (-(n : ℝ)) + 4 * ε ^ 2 := by
          rw [rpow_neg_n]
          field_simp
        calc (2 : ℝ) ^ (-(n : ℝ)) * ∑ x, q x ^ 2
            ≤ (2 : ℝ) ^ (-(n : ℝ)) * (1 + (2 : ℝ) ^ n * (4 * ε ^ 2)) :=
              mul_le_mul_of_nonneg_left h5 (by positivity)
          _ = (2 : ℝ) ^ (-(n : ℝ)) + 4 * ε ^ 2 := h7
          _ ≤ 1 := by nlinarith
      rw [h1, ← Real.sqrt_eq_rpow, ← card_weight_le t, ← hS]
      calc ∑ e ∈ S, |hadamard q e| = ∑ e ∈ S, 1 * |hadamard q e| := by simp
        _ ≤ Real.sqrt (∑ e ∈ S, 1 ^ 2) * Real.sqrt (∑ e ∈ S, |hadamard q e| ^ 2) :=
            Real.sum_mul_le_sqrt_mul_sqrt _ _ _
        _ ≤ Real.sqrt (S.card : ℝ) * 1 := by
            apply mul_le_mul
            · simp
            · rw [Real.sqrt_le_one]
              calc ∑ e ∈ S, |hadamard q e| ^ 2 ≤ ∑ e, hadamard q e ^ 2 := by
                    simp only [sq_abs]
                    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                      (fun e _ _ => sq_nonneg _)
                _ ≤ 1 := h2
            · exact Real.sqrt_nonneg _
            · exact Real.sqrt_nonneg _
        _ = Real.sqrt (S.card : ℝ) := mul_one _

end Main

end S3
end SharpQCap

open SharpQCap

/-- **Lemma S3.** The weight matrix built from a low-degree approximation of `NORₙ`. -/
theorem solution (C : ℝ) (hC : IsNORApproxConst C) (n t : ℕ)
    (ht₁ : 4 * C * Real.sqrt n ≤ t) (ht₂ : (t : ℝ) ≤ n / 2) :
    ∃ W : Matrix (Fin n → Bool) (Fin n → Bool) ℝ, W.IsSymm ∧
      W *ᵥ (fun _ => (1 : ℝ)) = (fun _ => 1) ∧
      (∀ x y, W x y ≠ 0 → agree x y ≤ t) ∧
      opNormR (W - Umat n) ≤ 2 * Real.exp (-((1 / (4 * C ^ 2)) * (t : ℝ) ^ 2 / n)) ∧
      ∀ x, ∑ y, |W x y| ≤
        (∑ j ∈ Finset.range (t + 1), (n.choose j : ℝ)) ^ ((1 : ℝ) / 2) :=
  SharpQCap.S3.main_S3 C hC n t ht₁ ht₂
