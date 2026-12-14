-- Prove2me | solution 1 for DCPSim.proposition_5
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:18:00.175511+00:00
-- url     : https://prove2.me/submissions/3831f474-3c77-4e9e-a5f5-9171fd98390d

import Mathlib
import Definitions.hex_be.hex_a0.Def_DCPSim_Basic
import Definitions.hex_5a.hex_d8.Def_DCPSim_Groups
import Definitions.hex_ab.hex_c4.Def_DCPSim_Stab

open DCPSim

namespace P2M_13d1e5a3

variable {n : ℕ}

/-! ### Bits and scalars -/

lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

lemma add_self_bits (a : Bits n) : a + a = 0 := by
  ext i
  simp only [Pi.add_apply, Pi.zero_apply]
  rcases zmod2_cases (a i) with h | h <;> rw [h] <;> decide

lemma pow_mod_of_pow_eq_one {x : ℂ} {k : ℕ} (hx : x ^ k = 1) (m : ℕ) :
    x ^ (m % k) = x ^ m := by
  conv_rhs => rw [← Nat.mod_add_div m k, pow_add, pow_mul, hx, one_pow, mul_one]

lemma ω8_ne_zero : ω8 ≠ 0 := Complex.exp_ne_zero _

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

lemma w8_one : w8 1 = ω8 := by
  have : (1 : ZMod 8).val = 1 := rfl
  rw [w8, this, pow_one]

lemma w8_two : w8 2 = Complex.I := by
  have : (2 : ZMod 8).val = 2 := rfl
  simp [w8, this, ω8_sq]

lemma w8_four : w8 4 = -1 := by
  have : (4 : ZMod 8).val = 4 := rfl
  rw [w8, this, show 4 = 2 * 2 by norm_num, pow_mul, ω8_sq, Complex.I_sq]

/-- `[b] ∈ ℤ₈` for a bit `b`. -/
abbrev bc (b : ZMod 2) : ZMod 8 := bitCast b

lemma bc_zero : bc 0 = 0 := by simp [bc, bitCast]

lemma bc_one : bc 1 = 1 := by simp [bc, bitCast, ZMod.val_one]

/-! ### The group of admissible phase exponents -/

def thGens (n : ℕ) : Set (Bits n → ZMod 8) :=
  {θ | θ = (fun _ => 1) ∨ (∃ i, θ = fun w => 2 * bc (w i)) ∨
    (∃ i j, i < j ∧ θ = fun w => 4 * (bc (w i) * bc (w j)))}

def Th (n : ℕ) : AddSubgroup (Bits n → ZMod 8) := AddSubgroup.closure (thGens n)

lemma th_one : (fun _ => (1 : ZMod 8) : Bits n → ZMod 8) ∈ Th n :=
  AddSubgroup.subset_closure (Or.inl rfl)

lemma th_two (i : Fin n) : (fun w : Bits n => 2 * bc (w i)) ∈ Th n :=
  AddSubgroup.subset_closure (Or.inr (Or.inl ⟨i, rfl⟩))

lemma th_four_lt {i j : Fin n} (h : i < j) :
    (fun w : Bits n => 4 * (bc (w i) * bc (w j))) ∈ Th n :=
  AddSubgroup.subset_closure (Or.inr (Or.inr ⟨i, j, h, rfl⟩))

lemma th_four {i j : Fin n} (h : i ≠ j) :
    (fun w : Bits n => 4 * (bc (w i) * bc (w j))) ∈ Th n := by
  rcases lt_or_gt_of_ne h with h' | h'
  · exact th_four_lt h'
  · have e : (fun w : Bits n => 4 * (bc (w i) * bc (w j))) =
        fun w => 4 * (bc (w j) * bc (w i)) := by
      funext w; ring
    rw [e]; exact th_four_lt h'

lemma th_const (c : ZMod 8) : (fun _ => c : Bits n → ZMod 8) ∈ Th n := by
  have : (fun _ => c : Bits n → ZMod 8) = c.val • (fun _ => (1 : ZMod 8)) := by
    funext w; simp
  rw [this]; exact AddSubgroup.nsmul_mem _ th_one _

lemma th_four_self (i : Fin n) : (fun w : Bits n => 4 * bc (w i)) ∈ Th n := by
  have : (fun w : Bits n => 4 * bc (w i)) =
      (fun w : Bits n => 2 * bc (w i)) + (fun w : Bits n => 2 * bc (w i)) := by
    funext w; simp only [Pi.add_apply]; ring
  rw [this]; exact add_mem (th_two i) (th_two i)

lemma th_translate {θ : Bits n → ZMod 8} (hθ : θ ∈ Th n) (a : Bits n) :
    (fun w => θ (w + a)) ∈ Th n := by
  induction hθ using AddSubgroup.closure_induction with
  | mem θ h =>
    rcases h with rfl | ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ <;> beta_reduce
    · exact th_one
    · rcases zmod2_cases (a i) with ha | ha
      · have e : (fun w : Bits n => 2 * bc ((w + a) i)) = fun w => 2 * bc (w i) := by
          funext w; simp [ha]
        rw [e]; exact th_two i
      · have e : (fun w : Bits n => 2 * bc ((w + a) i)) =
            (fun _ => (2 : ZMod 8)) - fun w => 2 * bc (w i) := by
          funext w; simp only [Pi.add_apply, Pi.sub_apply, ha]
          generalize w i = x; revert x; decide
        rw [e]; exact sub_mem (th_const 2) (th_two i)
    · have hij' : i ≠ j := hij.ne
      rcases zmod2_cases (a i) with ha | ha <;> rcases zmod2_cases (a j) with hb | hb
      · have e : (fun w : Bits n => 4 * (bc ((w + a) i) * bc ((w + a) j))) =
            fun w => 4 * (bc (w i) * bc (w j)) := by
          funext w; simp [ha, hb]
        rw [e]; exact th_four hij'
      · have e : (fun w : Bits n => 4 * (bc ((w + a) i) * bc ((w + a) j))) =
            (fun w => 4 * (bc (w i) * bc (w j))) + (fun w => 4 * bc (w i)) := by
          funext w; simp only [Pi.add_apply, ha, hb]
          generalize w i = x; generalize w j = y; revert x y; decide
        rw [e]; exact add_mem (th_four hij') (th_four_self i)
      · have e : (fun w : Bits n => 4 * (bc ((w + a) i) * bc ((w + a) j))) =
            (fun w => 4 * (bc (w i) * bc (w j))) + (fun w => 4 * bc (w j)) := by
          funext w; simp only [Pi.add_apply, ha, hb]
          generalize w i = x; generalize w j = y; revert x y; decide
        rw [e]; exact add_mem (th_four hij') (th_four_self j)
      · have e : (fun w : Bits n => 4 * (bc ((w + a) i) * bc ((w + a) j))) =
            (fun w => 4 * (bc (w i) * bc (w j))) + (fun w => 4 * bc (w i)) +
              (fun w => 4 * bc (w j)) + (fun _ => 4) := by
          funext w; simp only [Pi.add_apply, ha, hb]
          generalize w i = x; generalize w j = y; revert x y; decide
        rw [e]
        exact add_mem (add_mem (add_mem (th_four hij') (th_four_self i)) (th_four_self j))
          (th_const 4)
  | zero => exact zero_mem _
  | add θ₁ θ₂ _ _ h₁ h₂ => exact add_mem h₁ h₂
  | neg θ _ h => exact neg_mem h

/-! ### Monomial matrices -/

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

/-- `g = diag(ω₈^θ) X(a)` with an admissible phase exponent `θ`. -/
def IsPM (g : Mat n) : Prop :=
  ∃ (a : Bits n) (θ : Bits n → ZMod 8), θ ∈ Th n ∧
    g = Matrix.diagonal (fun w => w8 (θ w)) * Xs a

lemma isPM_mul {g h : Mat n} (hg : IsPM g) (hh : IsPM h) : IsPM (g * h) := by
  obtain ⟨a₁, θ₁, h₁, rfl⟩ := hg
  obtain ⟨a₂, θ₂, h₂, rfl⟩ := hh
  refine ⟨a₁ + a₂, θ₁ + fun w => θ₂ (w + a₁), add_mem h₁ (th_translate h₂ a₁), ?_⟩
  rw [diag_X_mul]
  congr 2
  funext w
  simp only [Pi.add_apply, w8_add]

lemma inv_form {u : (Mat n)ˣ} {a : Bits n} {θ : Bits n → ZMod 8}
    (e : (u : Mat n) = Matrix.diagonal (fun w => w8 (θ w)) * Xs a) :
    ((u⁻¹ : (Mat n)ˣ) : Mat n) = Matrix.diagonal (fun w => w8 (-θ (w + a))) * Xs a := by
  apply Units.inv_eq_of_mul_eq_one_left
  rw [e, diag_X_mul, add_self_bits, Xs_zero, Matrix.mul_one]
  have : (fun w => w8 (-θ (w + a)) * w8 (θ (w + a))) = fun _ => (1 : ℂ) := by
    funext w; exact w8_neg_mul _
  rw [this, Matrix.diagonal_one]

lemma isPM_inv (u : (Mat n)ˣ) (hu : IsPM (u : Mat n)) : IsPM ((u⁻¹ : (Mat n)ˣ) : Mat n) := by
  obtain ⟨a, θ, hθ, e⟩ := hu
  exact ⟨a, fun w => -θ (w + a), neg_mem (th_translate hθ a), inv_form e⟩

lemma isPM_gen (U : Mat n) (hU : U ∈ dcpGens n) : IsPM U := by
  rcases hU with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
  · refine ⟨0, fun _ => 1, th_one, ?_⟩
    beta_reduce
    rw [Xs_zero, Matrix.mul_one]
    ext y x
    simp [Matrix.diagonal_apply, Matrix.one_apply, w8_one]
  · refine ⟨eb i, fun _ => 0, zero_mem _, ?_⟩
    beta_reduce
    simp only [w8_zero, Matrix.diagonal_one, Matrix.one_mul]
    rfl
  · refine ⟨0, fun w => 2 * bc (w i), th_two i, ?_⟩
    beta_reduce
    rw [Xs_zero, Matrix.mul_one]
    unfold Sq
    congr 1
    funext w
    rcases zmod2_cases (w i) with h | h <;> simp [h, bc_zero, bc_one, w8_two, w8_zero]
  · refine ⟨0, fun w => 4 * (bc (w i) * bc (w j)), th_four hij, ?_⟩
    beta_reduce
    rw [Xs_zero, Matrix.mul_one]
    unfold CZ
    congr 1
    funext w
    rcases zmod2_cases (w i) with h | h <;> rcases zmod2_cases (w j) with h' | h' <;>
      simp [h, h', bc_zero, bc_one, w8_four, w8_zero]

lemma dcp_isPM {g : (Mat n)ˣ} (hg : g ∈ DCPGroup n) : IsPM (g : Mat n) := by
  induction hg using Subgroup.closure_induction with
  | mem u hu => exact isPM_gen _ hu
  | one => exact ⟨0, 0, zero_mem _, by simp [w8_zero, Xs_zero]⟩
  | mul a b _ _ ha hb => rw [Units.val_mul]; exact isPM_mul ha hb
  | inv a _ ha => exact isPM_inv a ha

/-! ### Normal form `nfOp` and `π` -/

lemma val1_2 : (1 : ZMod 2).val = 1 := rfl

lemma val1_4 : (1 : ZMod 4).val = 1 := rfl

lemma bitCast_zero {m : ℕ} : (bitCast (0 : ZMod 2) : ZMod m) = 0 := by
  simp [bitCast]

lemma bitCast_one {m : ℕ} : (bitCast (1 : ZMod 2) : ZMod m) = 1 := by
  simp [bitCast, val1_2]

lemma bitCast_mul {m : ℕ} (a b : ZMod 2) :
    (bitCast (a * b) : ZMod m) = bitCast a * bitCast b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [bitCast_zero, bitCast_one]

lemma twoB_add (a b : ZMod 2) :
    (2 * bitCast (a + b) : ZMod 4) = 2 * bitCast a + 2 * bitCast b := by
  revert a b; decide

def twoBH : ZMod 2 →+ ZMod 4 where
  toFun b := 2 * bitCast b
  map_zero' := by simp [bitCast_zero]
  map_add' := twoB_add

lemma twoB_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    (2 * bitCast (∑ i ∈ s, f i) : ZMod 4) = ∑ i ∈ s, 2 * bitCast (f i) :=
  map_sum twoBH f s

/-- `ι a = i^a` for `a ∈ ℤ₄`. -/
noncomputable def ι (a : ZMod 4) : ℂ := Complex.I ^ a.val

lemma ι_add (a b : ZMod 4) : ι (a + b) = ι a * ι b := by
  unfold ι
  rw [ZMod.val_add, pow_mod_of_pow_eq_one Complex.I_pow_four, pow_add]

lemma ι_zero : ι 0 = 1 := by simp [ι]

lemma ι_ne_zero (a : ZMod 4) : ι a ≠ 0 := pow_ne_zero _ Complex.I_ne_zero

lemma w8_ne_zero (a : ZMod 8) : w8 a ≠ 0 := pow_ne_zero _ ω8_ne_zero

lemma ι_sum {α : Type*} (s : Finset α) (f : α → ZMod 4) :
    ι (∑ i ∈ s, f i) = ∏ i ∈ s, ι (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ι_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, ι_add, ih]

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

lemma phiSM_add (s₁ s₂ : Fin n → ZMod 4) (M₁ M₂ : Matrix (Fin n) (Fin n) (ZMod 2))
    (w : Bits n) : phiSM (s₁ + s₂) (M₁ + M₂) w = phiSM s₁ M₁ w + phiSM s₂ M₂ w := by
  rw [phi_eq, phi_eq, phi_eq, qf_addM, twoB_add]
  have : Lf (s₁ + s₂) w = Lf s₁ w + Lf s₂ w := by
    unfold Lf
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by simp only [Pi.add_apply]; ring)
  rw [this]; ring

lemma phiSM_neg (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2)) (w : Bits n) :
    phiSM (-s) M w = -phiSM s M w := by
  rw [phi_eq, phi_eq]
  have h1 : Lf (-s) w = -Lf s w := by
    unfold Lf
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ => by simp only [Pi.neg_apply]; ring)
  have h4 : (2 * bitCast (qf M w) : ZMod 4) = -(2 * bitCast (qf M w)) := by
    generalize qf M w = q; revert q; decide
  rw [h1, neg_add, ← h4]

lemma phiSM_zero (w : Bits n) : phiSM (0 : Fin n → ZMod 4) 0 w = 0 := by
  rw [phi_eq]; simp [Lf, qf, bitCast_zero]

lemma phiSM_single (i : Fin n) (w : Bits n) :
    phiSM (Pi.single i 1) 0 w = bitCast (w i) := by
  rw [phi_eq]
  have h1 : Lf (Pi.single i 1) w = bitCast (w i) := by
    unfold Lf
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [Pi.single_apply, hb]
    · simp
  have h2 : qf (0 : Matrix (Fin n) (Fin n) (ZMod 2)) w = 0 := by simp [qf]
  rw [h1, h2, bitCast_zero, mul_zero, add_zero]

/-- The symmetric matrix with ones exactly at `(i, j)` and `(j, i)`. -/
def Eij (i j : Fin n) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  fun a b => if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then 1 else 0

lemma Eij_eq_zero {i j a b : Fin n} (hc : ¬((a = i ∧ b = j) ∨ (a = j ∧ b = i))) :
    Eij i j a b = 0 :=
  if_neg hc

lemma Eij_symzd {i j : Fin n} (h : i ≠ j) : IsSymZD (Eij i j) := by
  refine ⟨Matrix.IsSymm.ext (fun a b => ?_), fun a => ?_⟩
  · have hc : ((b = i ∧ a = j) ∨ (b = j ∧ a = i)) ↔ ((a = i ∧ b = j) ∨ (a = j ∧ b = i)) := by
      tauto
    exact if_congr hc rfl rfl
  · apply Eij_eq_zero
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact h (h1.symm.trans h2)
    · exact h (h2.symm.trans h1)

lemma qf_Eij {i j : Fin n} (h : i < j) (w : Bits n) : qf (Eij i j) w = w i * w j := by
  unfold qf
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · rw [if_pos h, show Eij i j i j = 1 from if_pos (Or.inl ⟨rfl, rfl⟩), one_mul]
    · intro b _ hb
      split_ifs with hib
      · rw [Eij_eq_zero, zero_mul, zero_mul]
        rintro (⟨_, h2⟩ | ⟨h1, _⟩)
        · exact hb h2
        · exact h.ne h1
      · rfl
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro a _ ha
    refine Finset.sum_eq_zero (fun b _ => ?_)
    split_ifs with hab
    · rw [Eij_eq_zero, zero_mul, zero_mul]
      rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
      · exact ha h1
      · rw [h1, h2] at hab; exact absurd (hab.trans h) (lt_irrefl _)
    · rfl
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma phiSM_Eij {i j : Fin n} (h : i < j) (w : Bits n) :
    phiSM 0 (Eij i j) w = 2 * (bitCast (w i) * bitCast (w j)) := by
  rw [phi_eq, qf_Eij h, bitCast_mul]
  simp [Lf]

lemma symzd_zero : IsSymZD (0 : Matrix (Fin n) (Fin n) (ZMod 2)) :=
  ⟨Matrix.isSymm_zero, fun _ => rfl⟩

lemma symzd_add {M₁ M₂ : Matrix (Fin n) (Fin n) (ZMod 2)} (h₁ : IsSymZD M₁) (h₂ : IsSymZD M₂) :
    IsSymZD (M₁ + M₂) :=
  ⟨h₁.1.add h₂.1, fun i => by simp [h₁.2 i, h₂.2 i]⟩

lemma th_nf {θ : Bits n → ZMod 8} (hθ : θ ∈ Th n) :
    ∃ (k : ZMod 8) (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2)),
      IsSymZD M ∧ ∀ w, w8 (θ w) = w8 k * ι (phiSM s M w) := by
  induction hθ using AddSubgroup.closure_induction with
  | mem θ h =>
    rcases h with rfl | ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ <;> beta_reduce
    · exact ⟨1, 0, 0, symzd_zero, fun w => by rw [phiSM_zero, ι_zero, mul_one]⟩
    · refine ⟨0, Pi.single i 1, 0, symzd_zero, fun w => ?_⟩
      rw [phiSM_single, w8_zero, one_mul]
      rcases zmod2_cases (w i) with h | h
      · rw [h, bc_zero, bitCast_zero, mul_zero, ι_zero, w8_zero]
      · rw [h, bc_one, bitCast_one, mul_one, w8_two, ι, val1_4, pow_one]
    · refine ⟨0, 0, Eij i j, Eij_symzd hij.ne, fun w => ?_⟩
      rw [phiSM_Eij hij, w8_zero, one_mul]
      have h2 : (2 : ZMod 4).val = 2 := rfl
      rcases zmod2_cases (w i) with h | h <;> rcases zmod2_cases (w j) with h' | h' <;>
        simp [h, h', bc_zero, bc_one, bitCast_zero, bitCast_one, w8_zero, w8_four, ι_zero, ι, h2]
  | zero => exact ⟨0, 0, 0, symzd_zero, fun w => by simp [phiSM_zero, ι_zero, w8_zero]⟩
  | add θ₁ θ₂ _ _ h₁ h₂ =>
    obtain ⟨k₁, s₁, M₁, hM₁, e₁⟩ := h₁
    obtain ⟨k₂, s₂, M₂, hM₂, e₂⟩ := h₂
    refine ⟨k₁ + k₂, s₁ + s₂, M₁ + M₂, symzd_add hM₁ hM₂, fun w => ?_⟩
    rw [Pi.add_apply, w8_add, e₁, e₂, phiSM_add, ι_add, w8_add]
    ring
  | neg θ _ h =>
    obtain ⟨k, s, M, hM, e⟩ := h
    refine ⟨-k, -s, M, hM, fun w => ?_⟩
    have h1 : w8 (-θ w) * w8 (θ w) = 1 := w8_neg_mul _
    have h2 : (w8 (-k) * ι (phiSM (-s) M w)) * (w8 k * ι (phiSM s M w)) = 1 := by
      rw [phiSM_neg]
      calc (w8 (-k) * ι (-phiSM s M w)) * (w8 k * ι (phiSM s M w))
          = (w8 (-k) * w8 k) * (ι (-phiSM s M w) * ι (phiSM s M w)) := by ring
        _ = 1 := by rw [w8_neg_mul, ← ι_add, neg_add_cancel, ι_zero, mul_one]
    rw [e] at h1
    have hne : w8 k * ι (phiSM s M w) ≠ 0 := mul_ne_zero (w8_ne_zero k) (ι_ne_zero _)
    exact mul_right_cancel₀ hne (h1.trans h2.symm)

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
    simp [hm, ha, hb, bitCast_zero, bitCast_one, val1_2, ι, h2]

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

lemma nfOp_eq (k : ZMod 8) (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (x : Bits n) :
    nfOp k s M x = Matrix.diagonal (fun v => w8 k * ι (phiSM s M v)) * Xs x := by
  unfold nfOp
  rw [Dsm_eq, ← Matrix.smul_mul, ← Matrix.diagonal_smul]
  rfl

lemma diagX_apply (d : Bits n → ℂ) (a y x : Bits n) :
    (Matrix.diagonal d * Xs a) y x = if y = x + a then d y else 0 := by
  rw [Matrix.diagonal_mul]
  simp only [Xs, Matrix.of_apply, mul_ite, mul_one, mul_zero]

lemma shift_unique {d d' : Bits n → ℂ} {a a' : Bits n} (hd : ∀ w, d w ≠ 0)
    (e : Matrix.diagonal d * Xs a = Matrix.diagonal d' * Xs a') : a = a' := by
  have h := congrFun (congrFun e a) 0
  rw [diagX_apply, diagX_apply, zero_add, zero_add, if_pos rfl] at h
  by_contra hne
  rw [if_neg hne] at h
  exact hd a h

lemma piX_eq {g : Mat n} {a : Bits n} {θ : Bits n → ZMod 8} (hθ : θ ∈ Th n)
    (e : g = Matrix.diagonal (fun w => w8 (θ w)) * Xs a) : piX g = a := by
  have hex : ∃ x, ∃ (k : ZMod 8) (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2)),
      IsSymZD M ∧ g = nfOp k s M x := by
    obtain ⟨k, s, M, hM, hk⟩ := th_nf hθ
    refine ⟨a, k, s, M, hM, ?_⟩
    rw [e, nfOp_eq]
    congr 2
    funext w
    exact hk w
  obtain ⟨k, s, M, _, hk⟩ := Classical.epsilon_spec hex
  have hk' : g = nfOp k s M (piX g) := hk
  have h2 : Matrix.diagonal (fun w => w8 (θ w)) * Xs a =
      Matrix.diagonal (fun v => w8 k * ι (phiSM s M v)) * Xs (piX g) := by
    rw [← e, ← nfOp_eq]; exact hk'
  exact (shift_unique (fun w => w8_ne_zero _) h2).symm

lemma piX_one : piX ((1 : (Mat n)ˣ) : Mat n) = 0 :=
  piX_eq (θ := 0) (zero_mem _) (by simp [w8_zero, Xs_zero])

lemma piX_mul {a b : (Mat n)ˣ} (ha : a ∈ DCPGroup n) (hb : b ∈ DCPGroup n) :
    piX ((a * b : (Mat n)ˣ) : Mat n) = piX (a : Mat n) + piX (b : Mat n) := by
  obtain ⟨x₁, θ₁, h₁, e₁⟩ := dcp_isPM ha
  obtain ⟨x₂, θ₂, h₂, e₂⟩ := dcp_isPM hb
  rw [piX_eq h₁ e₁, piX_eq h₂ e₂]
  apply piX_eq (add_mem h₁ (th_translate h₂ x₁))
  rw [Units.val_mul, e₁, e₂, diag_X_mul]
  congr 2
  funext w
  simp only [Pi.add_apply, w8_add]

lemma piX_inv {a : (Mat n)ˣ} (ha : a ∈ DCPGroup n) :
    piX ((a⁻¹ : (Mat n)ˣ) : Mat n) = piX (a : Mat n) := by
  obtain ⟨x, θ, hθ, e⟩ := dcp_isPM ha
  rw [piX_eq hθ e]
  exact piX_eq (neg_mem (th_translate hθ x)) (inv_form e)

lemma diag_of_piX_zero {g : (Mat n)ˣ} (hg : g ∈ DCPGroup n) (h0 : piX (g : Mat n) = 0) :
    g ∈ DiagUnits n := by
  obtain ⟨x, θ, hθ, e⟩ := dcp_isPM hg
  have hx : x = 0 := (piX_eq hθ e).symm.trans h0
  apply Subgroup.subset_closure
  show (g : Mat n).IsDiag
  rw [e, hx, Xs_zero, Matrix.mul_one]
  exact Matrix.isDiag_diagonal _

end P2M_13d1e5a3

open P2M_13d1e5a3

theorem solution {n : ℕ} (G : Subgroup (Mat n)ˣ) (hG : G ≤ DCPGroup n) {r m : ℕ}
    (x : Fin r → Bits n) (hx : LinearIndependent (ZMod 2) x)
    (hxspan : Submodule.span (ZMod 2) (Set.range x) = XG G)
    (h : Fin r → (Mat n)ˣ) (hhG : ∀ j, h j ∈ G) (hhπ : ∀ j, piX (h j : Mat n) = x j)
    (δ : Fin m → (Mat n)ˣ) (hδ : Subgroup.closure (Set.range δ) = DeltaG G) :
    G = Subgroup.closure (Set.range δ ∪ Set.range h) := by
  classical
  have hδK : DeltaG G ≤ Subgroup.closure (Set.range δ ∪ Set.range h) := by
    rw [← hδ]; exact Subgroup.closure_mono Set.subset_union_left
  have hhK : ∀ j, h j ∈ Subgroup.closure (Set.range δ ∪ Set.range h) :=
    fun j => Subgroup.subset_closure (Or.inr ⟨j, rfl⟩)
  apply le_antisymm
  · intro g hg
    have hπ : piX (g : Mat n) ∈ Submodule.span (ZMod 2) (Set.range x) := by
      rw [hxspan]
      show piX (g : Mat n) ∈ Submodule.span (ZMod 2)
        ((fun g : (Mat n)ˣ => piX (g : Mat n)) '' (G : Set (Mat n)ˣ))
      exact Submodule.subset_span ⟨g, hg, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hπ
    have key : ∀ S : Finset (Fin r), ∃ h' ∈ Subgroup.closure (Set.range δ ∪ Set.range h),
        h' ∈ G ∧ piX (h' : Mat n) = ∑ j ∈ S, c j • x j := by
      intro S
      induction S using Finset.induction_on with
      | empty => exact ⟨1, one_mem _, one_mem _, by rw [Finset.sum_empty]; exact piX_one⟩
      | insert j S hj ih =>
        obtain ⟨h', hK', hG', hπ'⟩ := ih
        rw [Finset.sum_insert hj]
        rcases zmod2_cases (c j) with hc0 | hc1
        · exact ⟨h', hK', hG', by rw [hc0, zero_smul, zero_add, hπ']⟩
        · refine ⟨h j * h', mul_mem (hhK j) hK', mul_mem (hhG j) hG', ?_⟩
          rw [piX_mul (hG (hhG j)) (hG hG'), hhπ j, hπ', hc1, one_smul]
    obtain ⟨h', hK', hG', hπ'⟩ := key Finset.univ
    have hgh : g * h'⁻¹ ∈ DeltaG G := by
      refine Subgroup.mem_inf.mpr ⟨mul_mem hg (inv_mem hG'), ?_⟩
      apply diag_of_piX_zero (mul_mem (hG hg) (inv_mem (hG hG')))
      rw [piX_mul (hG hg) (inv_mem (hG hG')), piX_inv (hG hG'), hπ', hc, add_self_bits]
    have := mul_mem (hδK hgh) hK'
    rwa [inv_mul_cancel_right] at this
  · rw [Subgroup.closure_le]
    rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · have hδi : δ i ∈ DeltaG G := by rw [← hδ]; exact Subgroup.subset_closure ⟨i, rfl⟩
      exact (Subgroup.mem_inf.mp hδi).1
    · exact hhG j
