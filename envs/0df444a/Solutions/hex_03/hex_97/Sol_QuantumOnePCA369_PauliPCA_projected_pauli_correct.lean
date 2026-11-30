-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.projected_pauli_correct
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:46:38.16234+00:00
-- url     : https://prove2.me/submissions/c1ff4ed9-c787-44d4-afb3-1a2a31e56cf9

import Mathlib
import Definitions.hex_91.hex_3b.Def_MITMSynthesis_Timed
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
import Definitions.hex_5e.hex_2e.Def_QuantumOnePCA369_PauliPCA_Cost
import Definitions.hex_00.hex_fb.Def_QuantumOnePCA369_PauliPCA_ProjectedPauli
namespace QuantumOnePCA369.PauliPCA.PPAux
open MITMSynthesis QuantumOnePCA369.PauliPCA
theorem bind_val {α β : Type} (x : Timed α) (f : α → Timed β) :
    (x >>= f).val = (f x.val).val := rfl
theorem pure_val {α : Type} (a : α) : (pure a : Timed α).val = a := rfl
theorem op_val {α : Type} (a : α) : (op a).val = a := rfl
theorem tab_val {ι α : Type} [Fintype ι] (f : ι → Timed α) :
    (tab f).val = fun i => (f i).val := rfl
theorem sumC_val {ι β : Type} [Fintype ι] [AddCommMonoid β] (f : ι → Timed β) :
    (sumC f).val = ∑ i, (f i).val := rfl
theorem sgn_zero : sgn 0 = 1 := by simp [sgn]
theorem zmod2_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by revert b; decide
theorem sgn_one : sgn 1 = -1 := by simp [sgn, ZMod.val_one]
theorem sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · simp [sgn_zero]
  · simp [sgn_zero]
  · simp [sgn_zero]
  · rw [show (1 + 1 : ZMod 2) = 0 by decide, sgn_zero, sgn_one]; norm_num
theorem sgn_sq (a : ZMod 2) : sgn a * sgn a = 1 := by
  rcases zmod2_cases a with rfl | rfl
  · simp [sgn_zero]
  · rw [sgn_one]; norm_num
theorem star_sgn (a : ZMod 2) : star (sgn a) = sgn a := by
  rcases zmod2_cases a with rfl | rfl
  · simp [sgn_zero]
  · rw [sgn_one]; simp
theorem I_pow_mod (n : ℕ) : Complex.I ^ n = Complex.I ^ (n % 4) := by
  conv_lhs => rw [← Nat.mod_add_div n 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, mul_one]
theorem iPow_add (a b : ZMod 4) : iPow (a + b) = iPow a * iPow b := by
  unfold iPow
  rw [ZMod.val_add, ← I_pow_mod, pow_add]
theorem iPow_zero : iPow 0 = 1 := by simp [iPow]
theorem iPow_ne_zero (a : ZMod 4) : iPow a ≠ 0 := by
  unfold iPow; exact pow_ne_zero _ Complex.I_ne_zero
theorem star_iPow (a : ZMod 4) : star (iPow a) = iPow (-a) := by
  have h1 : iPow (-a) * iPow a = 1 := by rw [← iPow_add, neg_add_cancel, iPow_zero]
  have h2 : star (iPow a) * iPow a = 1 := by
    unfold iPow
    rw [star_pow, ← mul_pow]
    simp
  have hne := iPow_ne_zero a
  have : star (iPow a) * iPow a = iPow (-a) * iPow a := by rw [h1, h2]
  exact mul_right_cancel₀ hne this
def dd (b : ZMod 2) : ZMod 4 := 2 * ((b.val : ℕ) : ZMod 4)
theorem dd_add (a b : ZMod 2) : dd (a + b) = dd a + dd b := by
  revert a b; unfold dd; decide
theorem dd_zero : dd 0 = 0 := by unfold dd; decide
theorem dd_neg (a : ZMod 2) : -dd a = dd a := by
  revert a; unfold dd; decide
theorem dd_mul3 (a b c : ZMod 2) :
    dd (a * b * c) = 2 * ((a.val : ℕ) : ZMod 4) * ((b.val : ℕ) : ZMod 4) * ((c.val : ℕ) : ZMod 4) := by
  revert a b c; unfold dd; decide
theorem lift_add (a b : ZMod 2) : (((a + b).val : ℕ) : ZMod 4) =
    ((a.val : ℕ) : ZMod 4) + ((b.val : ℕ) : ZMod 4) +
      2 * ((a.val : ℕ) : ZMod 4) * ((b.val : ℕ) : ZMod 4) := by
  revert a b; decide
theorem lift_sq (a : ZMod 2) : ((a.val : ℕ) : ZMod 4) * ((a.val : ℕ) : ZMod 4) = ((a.val : ℕ) : ZMod 4) := by
  revert a; decide
theorem sgn_eq_iPow (b : ZMod 2) : sgn b = iPow (dd b) := by
  rcases zmod2_cases b with rfl | rfl
  · rw [sgn_zero, dd_zero, iPow_zero]
  · rw [sgn_one]; unfold iPow
    rw [show (dd 1).val = 2 by unfold dd; decide]; simp
end QuantumOnePCA369.PauliPCA.PPAux
namespace QuantumOnePCA369.PauliPCA.PPAux
open MITMSynthesis QuantumOnePCA369.PauliPCA
theorem sum_zmod2 {β : Type} [AddCommMonoid β] (g : ZMod 2 → β) : ∑ a : ZMod 2, g a = g 0 + g 1 :=
  Fin.sum_univ_two g
theorem sgn_sum {ι : Type} (s : Finset ι) (f : ι → ZMod 2) :
    sgn (∑ i ∈ s, f i) = ∏ i ∈ s, sgn (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sgn_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, sgn_add, ih]
theorem pauliXZ_apply (s t u v : ZMod 2) :
    pauliXZ s t u v = if u = v + s then sgn (t * v) else 0 := by
  rcases zmod2_cases s with rfl | rfl <;> rcases zmod2_cases t with rfl | rfl <;>
    rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl <;>
    simp [pauliXZ, pauliX, pauliZ, Matrix.mul_apply, Matrix.one_apply, sgn_zero,
      sgn_one]
theorem pauli_apply {n : ℕ} (x z a b : Bits n) :
    pauli x z a b = iPow (dot4 x z) * (if a = b + x then sgn (dot2 z b) else 0) := by
  show iPow (dot4 x z) * ∏ j, pauliXZ (x j) (z j) (a j) (b j) = _
  congr 1
  simp only [pauliXZ_apply]
  rw [Fintype.prod_ite_zero]
  have hiff : (∀ j, a j = b j + x j) ↔ a = b + x := by
    constructor
    · intro h; funext j; exact h j
    · intro h j; rw [h]; rfl
  by_cases h : a = b + x
  · rw [if_pos (hiff.2 h), if_pos h, dot2, sgn_sum]
  · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]
theorem dot2_cons {m : ℕ} (x : Bits (m + 1)) (a : ZMod 2) (y : Bits m) :
    dot2 x (Fin.cons (α := fun _ => ZMod 2) a y) = x 0 * a + dot2 (Fin.tail x) y := by
  unfold dot2
  rw [Fin.sum_univ_succ]
  simp [Fin.cons_zero, Fin.cons_succ, Fin.tail]
theorem sum_bits_succ {β : Type} [AddCommMonoid β] {m : ℕ} (g : Bits (m + 1) → β) :
    ∑ y : Bits (m + 1), g y =
      ∑ y : Bits m, g (Fin.cons (α := fun _ => ZMod 2) 0 y) +
        ∑ y : Bits m, g (Fin.cons (α := fun _ => ZMod 2) 1 y) := by
  rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ => ZMod 2)) (fun p => g (Fin.cons p.1 p.2)) g
    (fun p => rfl), Fintype.sum_prod_type, sum_zmod2]
theorem fwhtC_val {κ : Type} [Fintype κ] (c : ℂ) (m : ℕ) (f : Bits m → κ → ℂ)
    (x : Bits m) (j : κ) :
    (fwhtC c m f).val x j = c ^ m * ∑ y : Bits m, sgn (dot2 x y) * f y j := by
  induction m with
  | zero =>
    have hx : ∀ y : Bits 0, y = x := fun y => Subsingleton.elim _ _
    rw [Fintype.sum_eq_single x (fun y hy => absurd (hx y) hy)]
    simp [fwhtC, pure_val, dot2, sgn_zero]
  | succ m ih =>
    rw [fwhtC]
    simp only [bind_val, tab_val, op_val]
    rw [ih, ih, sum_bits_succ]
    simp only [dot2_cons, sgn_add, mul_zero, mul_one, sgn_zero, one_mul, Finset.mul_sum]
    rw [Finset.sum_add_distrib.symm, Finset.sum_add_distrib.symm, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    ring
end QuantumOnePCA369.PauliPCA.PPAux
namespace QuantumOnePCA369.PauliPCA.PPAux
open MITMSynthesis QuantumOnePCA369.PauliPCA
def lf (b : ZMod 2) : ZMod 4 := ((b.val : ℕ) : ZMod 4)
def Qf {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2)) (w : Bits m) : ZMod 4 :=
  ∑ i, ∑ j, lf (w i) * lf (A i j) * lf (w j)
def Cf {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2)) (x y : Bits m) : ZMod 4 :=
  ∑ i, ∑ j, lf (x i) * lf (A i j) * lf (y j)
def Bf {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2)) (x y : Bits m) : ZMod 2 :=
  ∑ i, ∑ j, x i * A i j * y j
theorem lf_add (a b : ZMod 2) : lf (a + b) = lf a + lf b + 2 * lf a * lf b := by
  unfold lf; exact lift_add a b
theorem h4 : (4 : ZMod 4) = 0 := by decide
theorem sum_swap_zero {m : ℕ} (f : Fin m → Fin m → ZMod 4) :
    ∑ i, ∑ j, 2 * (f i j + f j i) = 0 := by
  have hc : ∑ i, ∑ j, f j i = ∑ i, ∑ j, f i j := Finset.sum_comm
  have : ∑ i, ∑ j, 2 * (f i j + f j i) = 4 * ∑ i, ∑ j, f i j := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, hc]; ring
  rw [this, h4, zero_mul]
theorem Qf_add {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2)) (hA : A.IsSymm) (x y : Bits m) :
    Qf A (x + y) = Qf A x + Qf A y + 2 * Cf A x y := by
  have hs : ∀ i j, lf (A j i) = lf (A i j) := fun i j => by rw [hA.apply i j]
  let F : Fin m → Fin m → ZMod 4 := fun i j => lf (A i j) * (lf (x i) * lf (y i)) * (lf (x j) + lf (y j))
  have hterm : ∀ i j, lf ((x + y) i) * lf (A i j) * lf ((x + y) j) =
      lf (x i) * lf (A i j) * lf (x j) + lf (y i) * lf (A i j) * lf (y j) +
        (lf (x i) * lf (A i j) * lf (y j) + lf (y i) * lf (A i j) * lf (x j)) + 2 * (F i j + F j i) := by
    intro i j
    simp only [F, Pi.add_apply, lf_add, hs i j]
    linear_combination (lf (x i) * lf (y i) * lf (x j) * lf (y j) * lf (A i j)) * h4
  have hcross : ∑ i, ∑ j, lf (y i) * lf (A i j) * lf (x j) = ∑ i, ∑ j, lf (x i) * lf (A i j) * lf (y j) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
    rw [hs i j]; ring
  unfold Qf Cf
  simp only [hterm, Finset.sum_add_distrib, hcross, sum_swap_zero]
  ring
theorem dd_sum {ι : Type} (s : Finset ι) (f : ι → ZMod 2) : dd (∑ i ∈ s, f i) = ∑ i ∈ s, dd (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dd_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dd_add, ih]
theorem dd_Bf {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2)) (x y : Bits m) :
    dd (Bf A x y) = 2 * Cf A x y := by
  unfold Bf Cf
  simp only [dd_sum, dd_mul3, Finset.mul_sum, lf]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
theorem dot2_affine {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2)) (hA : A.IsSymm) (c x y : Bits m) :
    dot2 (A.mulVec x + c) (x + y) = Bf A x x + Bf A x y + dot2 (x + y) c := by
  have hs : ∀ i j, A j i = A i j := fun i j => hA.apply i j
  unfold dot2 Bf
  have hmv : ∀ i, (A.mulVec x + c) i = (∑ j, A i j * x j) + c i := by
    intro i; simp [Matrix.mulVec, dotProduct]
  simp only [hmv, Pi.add_apply]
  have e1 : ∀ i, ((∑ j, A i j * x j) + c i) * (x i + y i) =
      (∑ j, x i * A i j * x j) + (∑ j, y i * A i j * x j) + (x i + y i) * c i := by
    intro i
    have : ∑ j, A i j * x j * (x i + y i) = (∑ j, x i * A i j * x j) + (∑ j, y i * A i j * x j) := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro j _; ring
    rw [add_mul, Finset.sum_mul, this]; ring
  simp only [e1, Finset.sum_add_distrib]
  have e2 : ∑ i, ∑ j, y i * A i j * x j = ∑ i, ∑ j, x i * A i j * y j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
    rw [hs i j]; ring
  rw [e2]
end QuantumOnePCA369.PauliPCA.PPAux
namespace QuantumOnePCA369.PauliPCA.PPAux
open MITMSynthesis QuantumOnePCA369.PauliPCA
theorem phase_identity {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2)) (hA : A.IsSymm) (c x y : Bits m) :
    iPow (dot4 x (A.mulVec x + c) - Qf A x) * iPow (Qf A y) * star (iPow (Qf A (x + y))) *
        sgn (dot2 (x + y) c) =
      iPow (dot4 x (A.mulVec x + c)) * sgn (dot2 (A.mulVec x + c) (x + y)) := by
  rw [star_iPow, sgn_eq_iPow, sgn_eq_iPow, ← iPow_add, ← iPow_add, ← iPow_add, ← iPow_add]
  congr 1
  have hsq := Qf_add A hA x y
  have hxx : Qf A x + Qf A x = dd (Bf A x x) := by
    rw [dd_Bf]; unfold Qf Cf; ring
  have hxy := dd_Bf A x y
  have hD : dd (dot2 (A.mulVec x + c) (x + y)) = dd (Bf A x x) + dd (Bf A x y) + dd (dot2 (x + y) c) := by
    rw [dot2_affine A hA c x y, dd_add, dd_add]
  have hn1 := dd_neg (Bf A x x)
  have hn2 := dd_neg (Bf A x y)
  rw [hD]
  linear_combination (-1 : ZMod 4) * hsq - hxx + hxy + hn1 + hn2
theorem dot2_comm {m : ℕ} (a b : Bits m) : dot2 a b = dot2 b a := by
  unfold dot2; apply Finset.sum_congr rfl; intro i _; ring
theorem dot2_add_right {m : ℕ} (w a b : Bits m) : dot2 w (a + b) = dot2 w a + dot2 w b := by
  unfold dot2; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _
  simp only [Pi.add_apply]; ring
theorem char_sum {m : ℕ} (t : Bits m) :
    ∑ w : Bits m, sgn (dot2 w t) = if t = 0 then (2 : ℂ) ^ m else 0 := by
  have h1 : ∀ w : Bits m, sgn (dot2 w t) = ∏ j, sgn (w j * t j) := by
    intro w; unfold dot2; rw [sgn_sum]
  simp only [h1]
  rw [← Fintype.prod_sum (fun j b => sgn (b * t j))]
  have h2 : ∀ j, ∑ b : ZMod 2, sgn (b * t j) = if t j = 0 then 2 else 0 := by
    intro j
    rw [sum_zmod2, zero_mul, one_mul, sgn_zero]
    rcases zmod2_cases (t j) with h | h
    · rw [h, sgn_zero, if_pos rfl]; norm_num
    · rw [h, sgn_one, if_neg (by decide)]; ring
  simp only [h2]
  rw [Fintype.prod_ite_zero]
  have hiff : (∀ j, t j = 0) ↔ t = 0 := by
    constructor
    · intro h; funext j; exact h j
    · intro h j; rw [h]; rfl
  by_cases ht : t = 0
  · rw [if_pos (hiff.2 ht), if_pos ht]; simp
  · rw [if_neg (fun h => ht (hiff.1 h)), if_neg ht]
theorem conv_core {m : ℕ} (p q : Bits m → ℂ) (x : Bits m) :
    ∑ w, sgn (dot2 x w) * (((1 / 2 : ℂ) ^ m * ∑ y, sgn (dot2 w y) * p y) *
        star ((1 / 2 : ℂ) ^ m * ∑ y, sgn (dot2 w y) * q y)) =
      (1 / 2 : ℂ) ^ m * ∑ y, p y * star (q (x + y)) := by
  set h : ℂ := (1 / 2 : ℂ) ^ m with hh
  have hstar : ∀ w : Bits m, star (h * ∑ y, sgn (dot2 w y) * q y) = h * ∑ y, sgn (dot2 w y) * star (q y) := by
    intro w
    rw [star_mul', star_sum]
    congr 1
    · rw [hh]; simp
    · apply Finset.sum_congr rfl; intro y _; rw [star_mul', star_sgn]
  simp only [hstar]
  have e1 : ∀ w : Bits m, sgn (dot2 x w) * ((h * ∑ y, sgn (dot2 w y) * p y) *
      (h * ∑ y, sgn (dot2 w y) * star (q y))) =
      ∑ y, ∑ y', (h * h * (p y * star (q y'))) * sgn (dot2 w (x + y + y')) := by
    intro w
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y _
    apply Finset.sum_congr rfl; intro y' _
    rw [dot2_add_right, dot2_add_right, sgn_add, sgn_add, dot2_comm w x]
    ring
  simp only [e1]
  rw [Finset.sum_comm]
  have e2 : ∀ y : Bits m, ∑ w : Bits m, ∑ y', (h * h * (p y * star (q y'))) * sgn (dot2 w (x + y + y')) =
      h * h * (2 : ℂ) ^ m * (p y * star (q (x + y))) := by
    intro y
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, char_sum]
    have hc : ∀ y' : Bits m, (x + y + y' = 0) ↔ (x + y = y') := by
      intro y'
      constructor
      · intro h0; funext j; have := congrFun h0 j; simp only [Pi.add_apply, Pi.zero_apply] at this ⊢
        have h2 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
        exact h2 _ _ this
      · intro h0; rw [← h0]; funext j; simp only [Pi.add_apply, Pi.zero_apply]
        have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
        exact h2 _
    simp only [hc, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true]
    ring
  simp only [e2]
  rw [← Finset.mul_sum]
  rw [hh]
  have : (1 / 2 : ℂ) ^ m * (1 / 2) ^ m * 2 ^ m = (1 / 2) ^ m := by
    rw [mul_assoc, ← mul_pow]; norm_num
  rw [this]
end QuantumOnePCA369.PauliPCA.PPAux
namespace QuantumOnePCA369.PauliPCA.PPAux
open MITMSynthesis QuantumOnePCA369.PauliPCA
theorem assemble {m k₀ : ℕ} (u v : Bits m → Fin k₀ → ℂ) (x : Bits m) (a b : Fin k₀) :
    (2 : ℂ) ^ m * (fwhtC 1 m (fun w (ab : Fin k₀ × Fin k₀) =>
      (fwhtC (1 / 2) m u).val w ab.1 * star ((fwhtC (1 / 2) m v).val w ab.2))).val x (a, b) =
      ∑ y, u y a * star (v (x + y) b) := by
  rw [fwhtC_val]
  simp only [fwhtC_val, one_pow, one_mul]
  rw [conv_core (fun y => u y a) (fun y => v y b) x, ← mul_assoc, ← mul_pow]
  norm_num
theorem qf_eq {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2)) (y : Bits m) :
    ∑ i : Fin m × Fin m, ((((y i.1).val * (A i.1 i.2).val * (y i.2).val : ℕ)) : ZMod 4) = Qf A y := by
  rw [Fintype.sum_prod_type]; simp [Qf, lf, Nat.cast_mul]
theorem t_eq {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2)) (c x : Bits m) :
    ∑ i, ((((x i).val * ((∑ j, A i j * x j) + c i).val : ℕ)) : ZMod 4) = dot4 x (A.mulVec x + c) := by
  unfold dot4
  apply Finset.sum_congr rfl; intro i _
  simp [Matrix.mulVec, dotProduct, Nat.cast_mul]
theorem rhs_eq {m k₀ : ℕ} (V : Matrix (Bits m) (Fin k₀) ℂ) (x z : Bits m) (a b : Fin k₀) :
    (V.conjTranspose * pauli x z * V) a b =
      ∑ y, star (V y a) * (iPow (dot4 x z) * sgn (dot2 z (x + y))) * V (x + y) b := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pauli_apply, mul_ite, mul_zero]
  have h1 : ∀ j : Bits m, (∑ i : Bits m, if i = j + x then star (V i a) * (iPow (dot4 x z) * sgn (dot2 z j)) else 0) =
      star (V (j + x) a) * (iPow (dot4 x z) * sgn (dot2 z j)) := by
    intro j; rw [Finset.sum_ite_eq']; simp
  simp only [h1]
  rw [← Fintype.sum_equiv (Equiv.addRight x) (fun y => star (V (y + x + x) a) * (iPow (dot4 x z) * sgn (dot2 z (y + x))) * V (y + x) b)]
  · apply Finset.sum_congr rfl; intro y _
    have hxx : y + x + x = y := by
      funext j; simp only [Pi.add_apply]
      have h2 : ∀ a b : ZMod 2, a + b + b = a := by decide
      exact h2 _ _
    rw [hxx, add_comm y x]
  · intro y; rfl
end QuantumOnePCA369.PauliPCA.PPAux
open QuantumOnePCA369.PauliPCA QuantumOnePCA369.PauliPCA.PPAux MITMSynthesis in
theorem solution (ℓ m k₀ R : ℕ) (A : Fin R → SymF2 m) (c : Fin R → Bits m)
    (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ) (r : Fin R) (s : Bits ℓ) (x : Bits m) :
    (alg2 ℓ m k₀ R A c U).val r s x =
      (U s).conjTranspose * pauli x ((A r).1.mulVec x + c r) * U s := by
  ext a b
  simp only [alg2, alg2Round, tab_val, bind_val, op_val, sumC_val]
  dsimp only [tab, op]
  simp only [qf_eq, t_eq]
  rw [mul_assoc, assemble, rhs_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro y _
  have hph := phase_identity (A r).1 (A r).2 (c r) x y
  have hd : (∑ i, (x + y) i * c r i) = dot2 (x + y) (c r) := rfl
  rw [hd, star_mul', star_mul', star_star, star_sgn, ← hph]
  ring
