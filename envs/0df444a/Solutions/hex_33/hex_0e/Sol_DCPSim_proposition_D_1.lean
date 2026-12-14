-- Prove2me | solution 1 for DCPSim.proposition_D_1
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T13:14:36.244966+00:00
-- url     : https://prove2.me/submissions/9d400264-ab28-4f6e-8ddd-7a1cbcb0eb9f

import Mathlib
import Definitions.hex_be.hex_a0.Def_DCPSim_Basic
import Definitions.hex_0e.hex_03.Def_DCPSim_PhasePoly
import Definitions.hex_5a.hex_d8.Def_DCPSim_Groups

open DCPSim

namespace P2M_330e633e

variable {n : ℕ}

/-! ### Scalars -/

lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

lemma val1 : (1 : ZMod 2).val = 1 := rfl

lemma one_add_one_z2 : (1 + 1 : ZMod 2) = 0 := by decide

lemma four_z4 : (4 : ZMod 4) = 0 := by decide

lemma bitCast_zero {m : ℕ} : (bitCast (0 : ZMod 2) : ZMod m) = 0 := by
  simp [bitCast]

lemma bitCast_one {m : ℕ} : (bitCast (1 : ZMod 2) : ZMod m) = 1 := by
  simp [bitCast, val1]

lemma bitCast_mul {m : ℕ} (a b : ZMod 2) :
    (bitCast (a * b) : ZMod m) = bitCast a * bitCast b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [bitCast_zero, bitCast_one]

lemma bitCast_add {m : ℕ} (a b : ZMod 2) :
    (bitCast (a + b) : ZMod m) = bitCast a + bitCast b - 2 * bitCast a * bitCast b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · simp [bitCast_zero]
  · simp [bitCast_zero, bitCast_one]
  · simp [bitCast_zero, bitCast_one]
  · rw [one_add_one_z2, bitCast_zero, bitCast_one]
    ring

lemma twoB_add (a b : ZMod 2) :
    (2 * bitCast (a + b) : ZMod 4) = 2 * bitCast a + 2 * bitCast b := by
  rw [bitCast_add]
  linear_combination (- (bitCast a * bitCast b : ZMod 4)) * four_z4

def twoBH : ZMod 2 →+ ZMod 4 where
  toFun b := 2 * bitCast b
  map_zero' := by simp [bitCast_zero]
  map_add' := twoB_add

lemma twoB_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    (2 * bitCast (∑ i ∈ s, f i) : ZMod 4) = ∑ i ∈ s, 2 * bitCast (f i) :=
  map_sum twoBH f s

lemma two_bitCast_valcast (s : ZMod 4) :
    (2 * bitCast (((s.val : ℕ) : ZMod 2)) : ZMod 4) = 2 * s := by
  revert s; decide

/-- `ι a = i^a` for `a ∈ ℤ₄`. -/
noncomputable def ι (a : ZMod 4) : ℂ := Complex.I ^ a.val

lemma pow_mod_of_pow_eq_one {x : ℂ} {k : ℕ} (hx : x ^ k = 1) (m : ℕ) : x ^ (m % k) = x ^ m := by
  conv_rhs => rw [← Nat.mod_add_div m k, pow_add, pow_mul, hx, one_pow, mul_one]

lemma ι_add (a b : ZMod 4) : ι (a + b) = ι a * ι b := by
  unfold ι
  rw [ZMod.val_add, pow_mod_of_pow_eq_one Complex.I_pow_four, pow_add]

lemma ι_zero : ι 0 = 1 := by simp [ι]

lemma ι_sum {α : Type*} (s : Finset α) (f : α → ZMod 4) :
    ι (∑ i ∈ s, f i) = ∏ i ∈ s, ι (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ι_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, ι_add, ih]

lemma ι_twoB (b : ZMod 2) : ι (2 * bitCast b) = (-1 : ℂ) ^ b.val := by
  rcases zmod2_cases b with rfl | rfl
  · simp [bitCast_zero, ι_zero]
  · rw [bitCast_one, mul_one, val1]
    have : (2 : ZMod 4).val = 2 := rfl
    simp [ι, this]

lemma ω8_sq : ω8 ^ 2 = Complex.I := by
  unfold ω8
  rw [← Complex.exp_nat_mul]
  have h : ((2 : ℕ) : ℂ) * (↑Real.pi / 4 * Complex.I) = ↑Real.pi / 2 * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_pi_div_two_mul_I]

lemma ω8_pow_eight : ω8 ^ 8 = 1 := by
  rw [show 8 = 2 * 4 by norm_num, pow_mul, ω8_sq, Complex.I_pow_four]

lemma w8_add (a b : ZMod 8) : w8 (a + b) = w8 a * w8 b := by
  unfold w8
  rw [ZMod.val_add, pow_mod_of_pow_eq_one ω8_pow_eight, pow_add]

lemma w8_zero : w8 0 = 1 := by simp [w8]

lemma w8_neg_mul (k : ZMod 8) : w8 (-k) * w8 k = 1 := by
  rw [← w8_add, neg_add_cancel, w8_zero]

lemma val_two_cast (y : ZMod 4) : (2 * ((y.val : ℕ) : ZMod 8)).val = 2 * y.val := by
  revert y; decide

lemma w8_two_cast (y : ZMod 4) : w8 (2 * ((y.val : ℕ) : ZMod 8)) = ι y := by
  unfold w8 ι
  rw [val_two_cast, pow_mul, ω8_sq]

/-! ### Phase polynomials -/

/-- The linear part `s · v ∈ ℤ₄`. -/
def Lf (s : Fin n → ZMod 4) (v : Bits n) : ZMod 4 := ∑ a, s a * bitCast (v a)

/-- The quadratic form `∑_{a<b} M_{ab} v_a v_b ∈ 𝔽₂`. -/
def qf (M : Matrix (Fin n) (Fin n) (ZMod 2)) (v : Bits n) : ZMod 2 :=
  ∑ a, ∑ b, if a < b then M a b * v a * v b else 0

lemma phi_eq (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2)) (v : Bits n) :
    phiSM s M v = Lf s v + 2 * bitCast (qf M v) := by
  unfold phiSM Lf qf
  congr 1
  rw [twoB_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [twoB_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  split_ifs
  · rw [bitCast_mul, bitCast_mul]
  · rw [bitCast_zero, mul_zero]

lemma Lf_congr {s t : Fin n → ZMod 4} (h : ∀ i, s i = t i) (v : Bits n) : Lf s v = Lf t v := by
  unfold Lf
  exact Finset.sum_congr rfl (fun i _ => by rw [h i])

lemma Lf_add (s t : Fin n → ZMod 4) (v : Bits n) :
    Lf (fun i => s i + t i) v = Lf s v + Lf t v := by
  unfold Lf
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

lemma Lf_shift (s : Fin n → ZMod 4) (v x : Bits n) :
    Lf s (v + x) = Lf s x + Lf (fun i => s i * (1 - 2 * bitCast (x i))) v := by
  unfold Lf
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Pi.add_apply]
  rw [bitCast_add]
  ring

lemma qf_addM (M₁ M₂ : Matrix (Fin n) (Fin n) (ZMod 2)) (v : Bits n) :
    qf (M₁ + M₂) v = qf M₁ v + qf M₂ v := by
  unfold qf
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  split_ifs
  · simp only [Matrix.add_apply]; ring
  · simp

lemma cross_term (M : Matrix (Fin n) (Fin n) (ZMod 2)) (hM : IsSymZD M) (v x : Bits n) :
    (∑ a, ∑ b, if a < b then M a b * (v a * x b + x a * v b) else 0) =
      ∑ a, v a * (M.mulVec x) a := by
  have hsym : ∀ a b, M b a = M a b := fun a b => hM.1.apply a b
  have hdiag : ∀ a, M a a = 0 := hM.2
  have h1 : (∑ a, ∑ b, if a < b then M a b * (v a * x b + x a * v b) else 0) =
      (∑ a, ∑ b, if a < b then M a b * v a * x b else 0) +
        ∑ a, ∑ b, if a < b then M a b * x a * v b else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    split_ifs
    · ring
    · simp
  have h2 : (∑ a, ∑ b, if a < b then M a b * x a * v b else 0) =
      ∑ a, ∑ b, if b < a then M a b * v a * x b else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    split_ifs
    · rw [hsym]; ring
    · rfl
  have h3 : ((∑ a, ∑ b, if a < b then M a b * v a * x b else 0) +
        ∑ a, ∑ b, if b < a then M a b * v a * x b else 0) =
      ∑ a, ∑ b, M a b * v a * x b := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rcases lt_trichotomy a b with h | h | h
    · simp [h, not_lt_of_gt h]
    · subst h; simp [hdiag]
    · simp [h, not_lt_of_gt h]
  rw [h1, h2, h3]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun b _ => by ring)

lemma qf_shift (M : Matrix (Fin n) (Fin n) (ZMod 2)) (hM : IsSymZD M) (v x : Bits n) :
    qf M (v + x) = qf M v + qf M x + ∑ a, v a * (M.mulVec x) a := by
  rw [← cross_term M hM v x]
  unfold qf
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  split_ifs
  · simp only [Pi.add_apply]; ring
  · simp

lemma twoB_dot (z v : Bits n) :
    (2 * bitCast (dot z v) : ZMod 4) = Lf (fun i => 2 * bitCast (z i)) v := by
  unfold dot Lf
  rw [twoB_sum]
  exact Finset.sum_congr rfl (fun i _ => by rw [bitCast_mul]; ring)

lemma twoB_dotMul (v y : Bits n) :
    (2 * bitCast (∑ a, v a * y a) : ZMod 4) = Lf (fun a => 2 * bitCast (y a)) v := by
  rw [twoB_sum]
  unfold Lf
  exact Finset.sum_congr rfl (fun a _ => by rw [bitCast_mul]; ring)

lemma phi_shift (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2)) (hM : IsSymZD M)
    (v x : Bits n) :
    phiSM s M (v + x) = phiSM s M x +
      phiSM (fun i => s i * (1 - 2 * bitCast (x i)) + 2 * bitCast ((M.mulVec x) i)) M v := by
  rw [phi_eq, phi_eq, phi_eq, qf_shift M hM, twoB_add, twoB_add, twoB_dotMul, Lf_shift,
    Lf_add (fun i => s i * (1 - 2 * bitCast (x i))) (fun i => 2 * bitCast ((M.mulVec x) i))]
  ring

lemma phi_add (s₁ s₂ s₃ : Fin n → ZMod 4) (M₁ M₂ : Matrix (Fin n) (Fin n) (ZMod 2))
    (h : ∀ i, s₃ i = s₁ i + s₂ i) (v : Bits n) :
    phiSM s₁ M₁ v + phiSM s₂ M₂ v = phiSM s₃ (M₁ + M₂) v := by
  rw [phi_eq, phi_eq, phi_eq, qf_addM, twoB_add, Lf_congr h, Lf_add]
  ring

lemma phi_cancel (s₁ s₂ : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (h : ∀ i, s₁ i + s₂ i = 0) (v : Bits n) :
    phiSM s₁ M v + phiSM s₂ M v = 0 := by
  rw [phi_eq, phi_eq]
  have : Lf s₁ v + Lf s₂ v = 0 := by
    unfold Lf
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero (fun i _ => by rw [← add_mul, h i, zero_mul])
  linear_combination this + (bitCast (qf M v) : ZMod 4) * four_z4

lemma phi_twoZ (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2)) (z v : Bits n) :
    phiSM (fun i => s i + 2 * bitCast (z i)) M v = phiSM s M v + 2 * bitCast (dot z v) := by
  rw [phi_eq, phi_eq, twoB_dot, Lf_add]
  ring

/-! ### Matrices -/

lemma add_self_bits (a : Bits n) : a + a = 0 := by
  ext i
  simp only [Pi.add_apply, Pi.zero_apply]
  rcases zmod2_cases (a i) with h | h <;> rw [h] <;> decide

lemma Xs_zero : (Xs (0 : Bits n)) = 1 := by
  ext y x; simp [Xs, Matrix.one_apply]

lemma Xs_mul_diagonal (a : Bits n) (d : Bits n → ℂ) :
    Xs a * Matrix.diagonal d = Matrix.diagonal (fun w => d (w + a)) * Xs a := by
  ext y x
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Xs, Matrix.of_apply]
  split_ifs with h
  · subst h; simp [add_assoc, add_self_bits]
  · simp

lemma Xs_mul_Xs (a b : Bits n) : Xs a * Xs b = Xs (a + b) := by
  ext y x
  simp only [Xs, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  rw [add_assoc, add_comm b a]

lemma diag_X_mul (d₁ d₂ : Bits n → ℂ) (a₁ a₂ : Bits n) :
    Matrix.diagonal d₁ * Xs a₁ * (Matrix.diagonal d₂ * Xs a₂) =
      Matrix.diagonal (fun w => d₁ w * d₂ (w + a₁)) * Xs (a₁ + a₂) := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Xs a₁), Xs_mul_diagonal, Matrix.mul_assoc,
    Xs_mul_Xs, ← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]

lemma list_prod_diagonal {α : Type*} (l : List α) (f : α → Bits n → ℂ) :
    (l.map (fun a => Matrix.diagonal (f a))).prod =
      Matrix.diagonal (fun v => (l.map (fun a => f a v)).prod) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ih, Matrix.diagonal_mul_diagonal]
    simp

lemma list_prod_flatMap {α β M : Type*} [Monoid M] (l : List α) (g : α → List β) (F : β → M) :
    ((l.flatMap g).map F).prod = (l.map (fun a => ((g a).map F).prod)).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.map_append, List.prod_append, ih]

lemma list_prod_filter {β M : Type*} [Monoid M] (l : List β) (p : β → Bool) (F : β → M) :
    ((l.filter p).map F).prod = (l.map (fun b => if p b then F b else 1)).prod := by
  induction l with
  | nil => simp
  | cons b l ih => by_cases hb : p b <;> simp [hb, ih]

lemma S_entry (v : Bits n) (i : Fin n) (t : ZMod 4) :
    (if v i = 1 then Complex.I else 1) ^ t.val = ι (t * bitCast (v i)) := by
  rcases zmod2_cases (v i) with h | h
  · simp [h, bitCast_zero, ι_zero]
  · simp [h, bitCast_one, ι]

lemma CZ_entry (v : Bits n) (a b : Fin n) (m : ZMod 2) :
    (if v a = 1 ∧ v b = 1 then (-1 : ℂ) else 1) ^ m.val =
      ι (2 * (bitCast m * bitCast (v a) * bitCast (v b))) := by
  have h2 : (2 : ZMod 4).val = 2 := rfl
  rcases zmod2_cases m with hm | hm <;> rcases zmod2_cases (v a) with ha | ha <;>
    rcases zmod2_cases (v b) with hb | hb <;>
    simp [hm, ha, hb, bitCast_zero, bitCast_one, val1, ι, h2]

lemma Dsm_eq (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Dsm s M = Matrix.diagonal (fun v => ι (phiSM s M v)) := by
  unfold Dsm Sq CZ
  simp only [Matrix.diagonal_pow]
  rw [list_prod_diagonal, list_prod_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext v
  simp only [Pi.pow_apply]
  rw [← Fin.prod_univ_def]
  unfold pairsLex
  rw [list_prod_flatMap]
  simp only [List.map_map, Function.comp_def, list_prod_filter]
  simp only [← Fin.prod_univ_def, decide_eq_true_eq]
  unfold phiSM
  rw [ι_add, ι_sum, Finset.mul_sum, ι_sum]
  congr 1
  · exact Finset.prod_congr rfl (fun a _ => S_entry v a (s a))
  · refine Finset.prod_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum, ι_sum]
    refine Finset.prod_congr rfl (fun b _ => ?_)
    by_cases hab : a < b
    · rw [if_pos hab, if_pos hab]
      exact CZ_entry v a b (M a b)
    · rw [if_neg hab, if_neg hab, mul_zero, ι_zero]

lemma diag_mulVec_ket (d : Bits n → ℂ) (v : Bits n) :
    (Matrix.diagonal d).mulVec (ket v) = d v • ket v := by
  ext x
  simp only [Matrix.mulVec_diagonal, ket, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs with h
  · subst h; ring
  · simp

lemma part1 (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2)) (v : Bits n) :
    (Dsm s M).mulVec (ket v) = (Complex.I ^ (phiSM s M v).val) • ket v := by
  rw [Dsm_eq, diag_mulVec_ket]; rfl

lemma nfOp_eq (k : ZMod 8) (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (x : Bits n) :
    nfOp k s M x = Matrix.diagonal (fun v => w8 k * ι (phiSM s M v)) * Xs x := by
  unfold nfOp
  rw [Dsm_eq, ← Matrix.smul_mul, ← Matrix.diagonal_smul]
  rfl

lemma part2 (k₁ k₂ : ZMod 8) (s₁ s₂ : Fin n → ZMod 4) (M₁ M₂ : Matrix (Fin n) (Fin n) (ZMod 2))
    (x₁ x₂ : Bits n) (h₂ : IsSymZD M₂) :
    nfOp k₁ s₁ M₁ x₁ * nfOp k₂ s₂ M₂ x₂ =
      nfOp (k₁ + k₂ + 2 * ((phiSM s₂ M₂ x₁).val : ZMod 8))
        (fun i => s₁ i + s₂ i * (1 - 2 * bitCast (x₁ i)) + 2 * bitCast ((M₂.mulVec x₁) i))
        (M₁ + M₂) (x₁ + x₂) := by
  rw [nfOp_eq, nfOp_eq, nfOp_eq, diag_X_mul]
  refine congrArg (fun D => Matrix.diagonal D * Xs (x₁ + x₂)) (funext fun v => ?_)
  rw [phi_shift s₂ M₂ h₂ v x₁, ι_add, w8_add, w8_add, w8_two_cast,
    ← phi_add s₁ (fun i => s₂ i * (1 - 2 * bitCast (x₁ i)) + 2 * bitCast ((M₂.mulVec x₁) i))
      (fun i => s₁ i + s₂ i * (1 - 2 * bitCast (x₁ i)) + 2 * bitCast ((M₂.mulVec x₁) i))
      M₁ M₂ (fun i => add_assoc _ _ _) v, ι_add]
  ring

lemma inv_left (k₁ : ZMod 8) (s₁ : Fin n → ZMod 4) (M₁ : Matrix (Fin n) (Fin n) (ZMod 2))
    (x₁ : Bits n) (h₁ : IsSymZD M₁) :
    nfOp (-k₁ + 2 * ((phiSM (-s₁) M₁ x₁).val : ZMod 8))
        (fun i => -s₁ i * (1 - 2 * bitCast (x₁ i)) + 2 * bitCast ((M₁.mulVec x₁) i)) M₁ x₁ *
      nfOp k₁ s₁ M₁ x₁ = 1 := by
  rw [nfOp_eq, nfOp_eq, diag_X_mul, add_self_bits, Xs_zero, Matrix.mul_one,
    ← Matrix.diagonal_one]
  refine congrArg Matrix.diagonal (funext fun v => ?_)
  rw [phi_shift s₁ M₁ h₁ v x₁, ι_add, w8_add, w8_two_cast]
  have e1 : ι (phiSM (-s₁) M₁ x₁) * ι (phiSM s₁ M₁ x₁) = 1 := by
    rw [← ι_add, phi_cancel _ _ _ (fun i => by simp) x₁, ι_zero]
  have e2 : ι (phiSM (fun i => -s₁ i * (1 - 2 * bitCast (x₁ i)) +
        2 * bitCast ((M₁.mulVec x₁) i)) M₁ v) *
      ι (phiSM (fun i => s₁ i * (1 - 2 * bitCast (x₁ i)) +
        2 * bitCast ((M₁.mulVec x₁) i)) M₁ v) = 1 := by
    rw [← ι_add, phi_cancel _ _ _ (fun i => ?_) v, ι_zero]
    linear_combination (bitCast ((M₁.mulVec x₁) i) : ZMod 4) * four_z4
  have e3 := w8_neg_mul k₁
  calc _ = (w8 (-k₁) * w8 k₁) * (ι (phiSM (-s₁) M₁ x₁) * ι (phiSM s₁ M₁ x₁)) *
        (ι (phiSM (fun i => -s₁ i * (1 - 2 * bitCast (x₁ i)) +
          2 * bitCast ((M₁.mulVec x₁) i)) M₁ v) *
        ι (phiSM (fun i => s₁ i * (1 - 2 * bitCast (x₁ i)) +
          2 * bitCast ((M₁.mulVec x₁) i)) M₁ v)) := by ring
    _ = 1 := by rw [e1, e2, e3]; ring

lemma part3 (k₁ : ZMod 8) (s₁ : Fin n → ZMod 4) (M₁ : Matrix (Fin n) (Fin n) (ZMod 2))
    (x₁ : Bits n) (h₁ : IsSymZD M₁) :
    (nfOp k₁ s₁ M₁ x₁)⁻¹ =
      nfOp (-k₁ + 2 * ((phiSM (-s₁) M₁ x₁).val : ZMod 8))
        (fun i => -s₁ i * (1 - 2 * bitCast (x₁ i)) + 2 * bitCast ((M₁.mulVec x₁) i)) M₁ x₁ :=
  Matrix.inv_eq_left_inv (inv_left k₁ s₁ M₁ x₁ h₁)

lemma nfOp_inv_mul (k : ZMod 8) (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (x : Bits n) (h : IsSymZD M) : (nfOp k s M x)⁻¹ * nfOp k s M x = 1 := by
  rw [part3 k s M x h]; exact inv_left k s M x h

lemma nfOp_mul_inv (k : ZMod 8) (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (x : Bits n) (h : IsSymZD M) : nfOp k s M x * (nfOp k s M x)⁻¹ = 1 :=
  mul_eq_one_comm.mp (nfOp_inv_mul k s M x h)

lemma twoB_valcast_mul (t : ZMod 4) (y : ZMod 2) :
    (2 * bitCast (((t.val : ℕ) : ZMod 2) * y) : ZMod 4) = 2 * t * bitCast y := by
  rw [bitCast_mul, ← mul_assoc, two_bitCast_valcast]

lemma comm_key (k₁ k₂ : ZMod 8) (s₁ s₂ : Fin n → ZMod 4)
    (M₁ M₂ : Matrix (Fin n) (Fin n) (ZMod 2)) (x₁ x₂ : Bits n) (h₁ : IsSymZD M₁)
    (h₂ : IsSymZD M₂) (c : ZMod 4) (z : Bits n)
    (hc : c = phiSM s₂ M₂ x₁ - phiSM s₁ M₁ x₂)
    (hz : z = fun i => (M₂.mulVec x₁) i + (((s₂ i).val : ℕ) : ZMod 2) * x₁ i +
         (M₁.mulVec x₂) i + (((s₁ i).val : ℕ) : ZMod 2) * x₂ i) :
    ((Complex.I ^ c.val) • Zs z) * (nfOp k₂ s₂ M₂ x₂ * nfOp k₁ s₁ M₁ x₁) =
      nfOp k₁ s₁ M₁ x₁ * nfOp k₂ s₂ M₂ x₂ := by
  rw [nfOp_eq, nfOp_eq, diag_X_mul, diag_X_mul, Zs, ← Matrix.diagonal_smul, ← Matrix.mul_assoc,
    Matrix.diagonal_mul_diagonal, add_comm x₂ x₁]
  refine congrArg (fun D => Matrix.diagonal D * Xs (x₁ + x₂)) (funext fun v => ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← ι_twoB, phi_shift s₁ M₁ h₁ v x₂, phi_shift s₂ M₂ h₂ v x₁]
  have hL : Lf (fun i => 2 * bitCast (z i)) v + Lf s₂ v +
      Lf (fun i => s₁ i * (1 - 2 * bitCast (x₂ i)) + 2 * bitCast ((M₁.mulVec x₂) i)) v =
      Lf s₁ v + Lf (fun i => s₂ i * (1 - 2 * bitCast (x₁ i)) + 2 * bitCast ((M₂.mulVec x₁) i)) v := by
    subst hz
    unfold Lf
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    beta_reduce
    rw [twoB_add, twoB_add, twoB_add, twoB_valcast_mul, twoB_valcast_mul]
    linear_combination (bitCast (v i) * (s₂ i * bitCast (x₁ i) +
      bitCast ((M₁.mulVec x₂) i)) : ZMod 4) * four_z4
  have hE : c + 2 * bitCast (dot z v) + phiSM s₂ M₂ v +
      (phiSM s₁ M₁ x₂ + phiSM (fun i => s₁ i * (1 - 2 * bitCast (x₂ i)) +
        2 * bitCast ((M₁.mulVec x₂) i)) M₁ v) =
      phiSM s₁ M₁ v + (phiSM s₂ M₂ x₁ + phiSM (fun i => s₂ i * (1 - 2 * bitCast (x₁ i)) +
        2 * bitCast ((M₂.mulVec x₁) i)) M₂ v) := by
    rw [hc, phi_eq _ M₁ v, phi_eq _ M₁ v, phi_eq _ M₂ v, phi_eq _ M₂ v, twoB_dot]
    linear_combination hL
  have hE' := congrArg ι hE
  simp only [ι_add] at hE'
  rw [show Complex.I ^ c.val = ι c from rfl]
  simp only [ι_add]
  linear_combination (w8 k₁ * w8 k₂) * hE'

lemma conj_key (k₂ : ZMod 8) (s₂ : Fin n → ZMod 4) (M₂ : Matrix (Fin n) (Fin n) (ZMod 2))
    (x₂ : Bits n) (c : ZMod 4) (z : Bits n) :
    ((Complex.I ^ c.val) • Zs z) * nfOp k₂ s₂ M₂ x₂ =
      nfOp (k₂ + 2 * (c.val : ZMod 8)) (fun i => s₂ i + 2 * bitCast (z i)) M₂ x₂ := by
  rw [nfOp_eq, nfOp_eq, Zs, ← Matrix.diagonal_smul, ← Matrix.mul_assoc,
    Matrix.diagonal_mul_diagonal]
  refine congrArg (fun D => Matrix.diagonal D * Xs x₂) (funext fun v => ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [w8_add, w8_two_cast, phi_twoZ, ι_add, ← ι_twoB, show Complex.I ^ c.val = ι c from rfl]
  ring

end P2M_330e633e

open P2M_330e633e in
theorem solution {n : ℕ} :
    (∀ (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2)), IsSymZD M → ∀ v : Bits n,
      (Dsm s M).mulVec (ket v) = (Complex.I ^ (phiSM s M v).val) • ket v) ∧
    ∀ (k₁ k₂ : ZMod 8) (s₁ s₂ : Fin n → ZMod 4) (M₁ M₂ : Matrix (Fin n) (Fin n) (ZMod 2))
      (x₁ x₂ : Bits n), IsSymZD M₁ → IsSymZD M₂ →
      nfOp k₁ s₁ M₁ x₁ * nfOp k₂ s₂ M₂ x₂ =
          nfOp (k₁ + k₂ + 2 * ((phiSM s₂ M₂ x₁).val : ZMod 8))
            (fun i => s₁ i + s₂ i * (1 - 2 * bitCast (x₁ i)) + 2 * bitCast ((M₂.mulVec x₁) i))
            (M₁ + M₂) (x₁ + x₂) ∧
      (nfOp k₁ s₁ M₁ x₁)⁻¹ =
          nfOp (-k₁ + 2 * ((phiSM (-s₁) M₁ x₁).val : ZMod 8))
            (fun i => -s₁ i * (1 - 2 * bitCast (x₁ i)) + 2 * bitCast ((M₁.mulVec x₁) i))
            M₁ x₁ ∧
      (let c : ZMod 4 := phiSM s₂ M₂ x₁ - phiSM s₁ M₁ x₂
       let z : Bits n := fun i => (M₂.mulVec x₁) i + (((s₂ i).val : ℕ) : ZMod 2) * x₁ i +
         (M₁.mulVec x₂) i + (((s₁ i).val : ℕ) : ZMod 2) * x₂ i
       nfOp k₁ s₁ M₁ x₁ * nfOp k₂ s₂ M₂ x₂ * (nfOp k₁ s₁ M₁ x₁)⁻¹ * (nfOp k₂ s₂ M₂ x₂)⁻¹ =
           (Complex.I ^ c.val) • Zs z ∧
         nfOp k₁ s₁ M₁ x₁ * nfOp k₂ s₂ M₂ x₂ * (nfOp k₁ s₁ M₁ x₁)⁻¹ =
           nfOp (k₂ + 2 * (c.val : ZMod 8)) (fun i => s₂ i + 2 * bitCast (z i)) M₂ x₂) := by
  refine ⟨fun s M _ v => part1 s M v, fun k₁ k₂ s₁ s₂ M₁ M₂ x₁ x₂ h₁ h₂ =>
    ⟨part2 k₁ k₂ s₁ s₂ M₁ M₂ x₁ x₂ h₂, part3 k₁ s₁ M₁ x₁ h₁, ?_⟩⟩
  intro c z
  have hcomm : nfOp k₁ s₁ M₁ x₁ * nfOp k₂ s₂ M₂ x₂ * (nfOp k₁ s₁ M₁ x₁)⁻¹ *
      (nfOp k₂ s₂ M₂ x₂)⁻¹ = (Complex.I ^ c.val) • Zs z := by
    have hk := comm_key k₁ k₂ s₁ s₂ M₁ M₂ x₁ x₂ h₁ h₂ c z rfl rfl
    calc _ = ((Complex.I ^ c.val) • Zs z) * (nfOp k₂ s₂ M₂ x₂ * nfOp k₁ s₁ M₁ x₁) *
          (nfOp k₁ s₁ M₁ x₁)⁻¹ * (nfOp k₂ s₂ M₂ x₂)⁻¹ := by rw [hk]
      _ = ((Complex.I ^ c.val) • Zs z) * (nfOp k₂ s₂ M₂ x₂ *
          (nfOp k₁ s₁ M₁ x₁ * (nfOp k₁ s₁ M₁ x₁)⁻¹) * (nfOp k₂ s₂ M₂ x₂)⁻¹) := by
            simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [nfOp_mul_inv _ _ _ _ h₁, Matrix.mul_one, nfOp_mul_inv _ _ _ _ h₂, Matrix.mul_one]
  refine ⟨hcomm, ?_⟩
  calc nfOp k₁ s₁ M₁ x₁ * nfOp k₂ s₂ M₂ x₂ * (nfOp k₁ s₁ M₁ x₁)⁻¹
      = nfOp k₁ s₁ M₁ x₁ * nfOp k₂ s₂ M₂ x₂ * (nfOp k₁ s₁ M₁ x₁)⁻¹ *
          ((nfOp k₂ s₂ M₂ x₂)⁻¹ * nfOp k₂ s₂ M₂ x₂) := by
        rw [nfOp_inv_mul _ _ _ _ h₂, Matrix.mul_one]
    _ = ((Complex.I ^ c.val) • Zs z) * nfOp k₂ s₂ M₂ x₂ := by
        rw [← hcomm]; simp only [Matrix.mul_assoc]
    _ = _ := conj_key k₂ s₂ M₂ x₂ c z
