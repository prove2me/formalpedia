-- Prove2me | solution 1 for NestedCollisionTS.theorem_B_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:01:30.098227+00:00
-- url     : https://prove2.me/submissions/0f15a11d-98af-4437-a3f8-fa1e533e10c0

import Mathlib
import Definitions.hex_3c.hex_46.Def_NestedCollisionTS_Fourier

set_option autoImplicit false

open NestedCollisionTS

namespace B2

open Polynomial Finset

/-- The (signed) Krawtchouk number `K_j(w) = Σ_i (-1)^i C(j,i) C(n-j, w-i)`, i.e. the coefficient of
`z^w` in `(1 - z)^j (1 + z)^(n-j)`. -/
def kint (n j w : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (w + 1), (-1 : ℤ) ^ i * (j.choose i : ℤ) * ((n - j).choose (w - i) : ℤ)

/-- Generating polynomial of the Walsh characters graded by Hamming weight. -/
lemma gen_poly (n : ℕ) (S : Finset (Fin n)) :
    ∑ x : Fin n → Bool, C (walshChar S x) * (X : ℤ[X]) ^ hw x =
      (1 - X : ℤ[X]) ^ S.card * (1 + X) ^ (n - S.card) := by
  classical
  let g : Fin n → Bool → ℤ[X] := fun i b => if b = true then (if i ∈ S then -X else X) else 1
  have hterm : ∀ x : Fin n → Bool, ∏ i, g i (x i) = C (walshChar S x) * X ^ hw x := by
    intro x
    have h1 : ∏ i, g i (x i) = ∏ i ∈ univ.filter (fun i => x i = true),
        (if i ∈ S then -X else X : ℤ[X]) := by
      rw [Finset.prod_filter]
    have h2 : ∀ T : Finset (Fin n), ∏ i ∈ T, (if i ∈ S then -X else X : ℤ[X]) =
        (-1) ^ (T.filter (fun i => i ∈ S)).card * X ^ T.card := by
      intro T
      have : ∀ i ∈ T, (if i ∈ S then -X else X : ℤ[X]) = (if i ∈ S then -1 else 1) * X := by
        intro i _; split_ifs <;> ring
      rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    rw [h1, h2]
    have hc : ((univ.filter (fun i => x i = true)).filter (fun i => i ∈ S)).card =
        (S.filter (fun i => x i = true)).card := by
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    rw [hc]
    simp [walshChar, hw, map_pow, map_neg, map_one]
  have hsum : ∀ i : Fin n, ∑ b : Bool, g i b = if i ∈ S then 1 - X else 1 + X := by
    intro i
    rw [Fintype.sum_bool]
    simp only [g, if_true, Bool.false_eq_true, if_false]
    split_ifs <;> ring
  calc ∑ x : Fin n → Bool, C (walshChar S x) * (X : ℤ[X]) ^ hw x
      = ∑ x : Fin n → Bool, ∏ i, g i (x i) := by
        apply Finset.sum_congr rfl; intro x _; rw [hterm]
    _ = ∏ i, ∑ b : Bool, g i b := (Fintype.prod_sum g).symm
    _ = ∏ i, (if i ∈ S then 1 - X else 1 + X : ℤ[X]) := by
        apply Finset.prod_congr rfl; intro i _; exact hsum i
    _ = (1 - X : ℤ[X]) ^ S.card * (1 + X) ^ (n - S.card) := by
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
        congr 2
        · simp
        · have : (univ.filter fun i => i ∉ S) = Sᶜ := by ext; simp
          rw [this, Finset.card_compl, Fintype.card_fin]

lemma coeff_one_sub_X_pow (j k : ℕ) :
    ((1 - X : ℤ[X]) ^ j).coeff k = (-1) ^ k * (j.choose k : ℤ) := by
  have h : (1 - X : ℤ[X]) = -(X + C (-1)) := by simp; ring
  rw [h, neg_pow, show ((-1 : ℤ[X]) ^ j) = C ((-1) ^ j) by simp, coeff_C_mul, coeff_X_add_C_pow]
  rcases le_or_gt k j with hkj | hkj
  · have : (-1 : ℤ) ^ j = (-1) ^ (j - k) * (-1) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkj]
    rw [this]
    have h2 : ((-1 : ℤ) ^ (j - k)) * (-1) ^ (j - k) = 1 := by
      rw [← mul_pow]; simp
    calc (-1) ^ (j - k) * (-1) ^ k * ((-1) ^ (j - k) * (j.choose k : ℤ))
        = ((-1 : ℤ) ^ (j - k) * (-1) ^ (j - k)) * ((-1) ^ k * (j.choose k : ℤ)) := by ring
      _ = (-1) ^ k * (j.choose k : ℤ) := by rw [h2, one_mul]
  · rw [Nat.choose_eq_zero_of_lt hkj]; simp

lemma coeff_kraw (n j w : ℕ) :
    ((1 - X : ℤ[X]) ^ j * (1 + X) ^ (n - j)).coeff w = kint n j w := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, kint]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_one_sub_X_pow, coeff_one_add_X_pow]

lemma sum_hw_eq (n : ℕ) (S : Finset (Fin n)) (w : ℕ) :
    ∑ x : Fin n → Bool, (if hw x = w then walshChar S x else 0) = kint n S.card w := by
  rw [← coeff_kraw, ← gen_poly, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro x _
  rw [coeff_C_mul_X_pow]
  by_cases h : hw x = w
  · simp [h]
  · rw [if_neg h, if_neg (fun h' => h h'.symm)]

lemma hw_le (n : ℕ) (x : Fin n → Bool) : hw x ≤ n := by
  unfold hw
  calc (univ.filter fun i => x i = true).card ≤ (univ : Finset (Fin n)).card :=
        Finset.card_filter_le _ _
    _ = n := Finset.card_fin n

lemma walshCoeff_sym (n : ℕ) (F : ℕ → ℝ) (S : Finset (Fin n)) :
    walshCoeff (fun x => F (hw x)) S =
      ((2 : ℝ) ^ n)⁻¹ * ∑ w ∈ Finset.range (n + 1), F w * (kint n S.card w : ℝ) := by
  unfold walshCoeff
  congr 1
  have h1 : ∀ x : Fin n → Bool, F (hw x) * (walshChar S x : ℝ) =
      ∑ w ∈ Finset.range (n + 1), if hw x = w then F w * (walshChar S x : ℝ) else 0 := by
    intro x
    rw [Finset.sum_ite_eq]
    rw [if_pos (Finset.mem_range.mpr (Nat.lt_succ_of_le (hw_le n x)))]
  rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  rw [← sum_hw_eq n S w]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> simp

lemma weightAbove_sym (n d : ℕ) (F : ℕ → ℝ) :
    weightAbove d (fun x : Fin n → Bool => F (hw x)) =
      ∑ j ∈ Finset.range (n + 1), if d < j then (n.choose j : ℝ) *
        (((2 : ℝ) ^ n)⁻¹ * ∑ w ∈ Finset.range (n + 1), F w * (kint n j w : ℝ)) ^ 2 else 0 := by
  unfold weightAbove
  rw [Finset.sum_filter]
  simp_rw [walshCoeff_sym]
  rw [← Finset.powerset_univ]
  rw [Finset.sum_powerset_apply_card (fun m => if d < m then
      (((2 : ℝ) ^ n)⁻¹ * ∑ w ∈ Finset.range (n + 1), F w * (kint n m w : ℝ)) ^ 2 else 0)]
  rw [Finset.card_univ, Fintype.card_fin]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp [nsmul_eq_mul]

lemma weight_int (d : ℕ) (Fz : ℕ → ℤ) :
    weightAbove d (fun x : Fin 40 → Bool => ((Fz (hw x) : ℤ) : ℝ)) =
      ((∑ j ∈ Finset.range 41, if d < j then ((Nat.choose 40 j : ℕ) : ℤ) *
        (∑ w ∈ Finset.range 41, Fz w * kint 40 j w) ^ 2 else 0 : ℤ) : ℝ) / 2 ^ 80 := by
  rw [weightAbove_sym 40 d (fun w => ((Fz w : ℤ) : ℝ))]
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs
  · field_simp
  · simp

def Fzf (w : ℕ) : ℤ := if w % 6 = 0 ∨ w % 6 = 1 ∨ w % 6 = 5 then 1 else -1
def Fzg (w : ℕ) : ℤ := if w % 6 = 3 ∨ w % 6 = 4 ∨ w % 6 = 5 then 1 else -1
def Fzfg (w : ℕ) : ℤ := Fzf w * Fzg w

lemma tf : (∑ j ∈ Finset.range 41, if 13 < j then ((Nat.choose 40 j : ℕ) : ℤ) *
    (∑ w ∈ Finset.range 41, Fzf w * kint 40 j w) ^ 2 else 0 : ℤ) =
      228879467727234771738640 := by decide +kernel

lemma tg : (∑ j ∈ Finset.range 41, if 13 < j then ((Nat.choose 40 j : ℕ) : ℤ) *
    (∑ w ∈ Finset.range 41, Fzg w * kint 40 j w) ^ 2 else 0 : ℤ) =
      228879467727234771738640 := by decide +kernel

lemma tfg : (∑ j ∈ Finset.range 41, if 26 < j then ((Nat.choose 40 j : ℕ) : ℤ) *
    (∑ w ∈ Finset.range 41, Fzfg w * kint 40 j w) ^ 2 else 0 : ℤ) =
      930910824212975595997632 := by decide +kernel

lemma fB_eq : fB = fun x => ((Fzf (hw x) : ℤ) : ℝ) := by
  funext x
  unfold fB Fzf
  split_ifs <;> simp

lemma gB_eq : gB = fun x => ((Fzg (hw x) : ℤ) : ℝ) := by
  funext x
  unfold gB Fzg
  split_ifs <;> simp

lemma fgB_eq : (fun x => fB x * gB x) = fun x => ((Fzfg (hw x) : ℤ) : ℝ) := by
  funext x
  rw [fB_eq, gB_eq]
  simp [Fzfg]

lemma wf : weightAbove 13 fB = 14304966732952173233665 / 2 ^ 76 := by
  rw [fB_eq, weight_int, tf]; norm_num

lemma wg : weightAbove 13 gB = 14304966732952173233665 / 2 ^ 76 := by
  rw [gB_eq, weight_int, tg]; norm_num

lemma wfg : weightAbove 26 (fun x => fB x * gB x) = 14545481628327743687463 / 2 ^ 74 := by
  rw [fgB_eq, weight_int, tfg]; norm_num

end B2

theorem solution :
    weightAbove 13 fB = weightAbove 13 gB ∧
      weightAbove 13 fB = 14304966732952173233665 / 2 ^ 76 ∧
      weightAbove 26 (fun x => fB x * gB x) = 14545481628327743687463 / 2 ^ 74 ∧
      weightAbove 26 (fun x => fB x * gB x) - 4 * weightAbove 13 fB =
        240514895375570453798 / 2 ^ 74 ∧
      4 * weightAbove 13 fB < weightAbove 26 (fun x => fB x * gB x) := by
  refine ⟨?_, B2.wf, B2.wfg, ?_, ?_⟩
  · rw [B2.wf, B2.wg]
  · rw [B2.wf, B2.wfg]; norm_num
  · rw [B2.wf, B2.wfg]; norm_num
