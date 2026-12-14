-- Prove2me | solution 1 for DCPSim.corollary_1
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:20:34.211561+00:00
-- url     : https://prove2.me/submissions/3d333038-584b-4178-a7ab-7c88bee2a89f

import Mathlib
import Definitions.hex_be.hex_a0.Def_DCPSim_Basic
import Definitions.hex_5a.hex_d8.Def_DCPSim_Groups
import Definitions.hex_ab.hex_c4.Def_DCPSim_Stab

open DCPSim

namespace P2M_15cb8b7d

variable {n : ℕ}

lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

lemma one_add_one_z2 : (1 + 1 : ZMod 2) = 0 := by decide

lemma val1_2 : (1 : ZMod 2).val = 1 := rfl
lemma val1_4 : (1 : ZMod 4).val = 1 := rfl
lemma val1_8 : (1 : ZMod 8).val = 1 := rfl

lemma neg_bits (a : Bits n) : -a = a := by
  funext i; exact ZMod.neg_eq_self_mod_two _

lemma sub_bits (a b : Bits n) : a - b = a + b := by
  rw [sub_eq_add_neg, neg_bits]

lemma add_self_bits (a : Bits n) : a + a = 0 := by
  funext i
  simp only [Pi.add_apply, Pi.zero_apply]
  rcases zmod2_cases (a i) with h | h <;> rw [h] <;> decide

/-! ### Roots of unity -/

lemma omega8_prim : IsPrimitiveRoot ω8 8 := by
  have h : ω8 = Complex.exp (2 * Real.pi * Complex.I / ((8 : ℕ) : ℂ)) := by
    unfold ω8; congr 1; push_cast; ring
  rw [h]; exact Complex.isPrimitiveRoot_exp 8 (by norm_num)

lemma omega8_ne_zero : ω8 ≠ 0 := Complex.exp_ne_zero _

lemma omega8_pow_eight : ω8 ^ 8 = 1 := omega8_prim.pow_eq_one

lemma omega8_sq : ω8 ^ 2 = Complex.I := by
  unfold ω8
  rw [← Complex.exp_nat_mul]
  have : ((2 : ℕ) : ℂ) * (↑Real.pi / 4 * Complex.I) = (↑Real.pi / 2 : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  simp

lemma omega8_pow_four : ω8 ^ 4 = -1 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, omega8_sq, Complex.I_sq]

lemma w8_add (a b : ZMod 8) : w8 (a + b) = w8 a * w8 b := by
  unfold w8
  rw [ZMod.val_add, ← pow_eq_pow_mod _ omega8_pow_eight, pow_add]

lemma w8_ne_zero (k : ZMod 8) : w8 k ≠ 0 := pow_ne_zero _ omega8_ne_zero

lemma w8_inj {k k' : ZMod 8} (h : w8 k = w8 k') : k = k' := by
  unfold w8 at h
  exact ZMod.val_injective _ (omega8_prim.pow_inj (ZMod.val_lt k) (ZMod.val_lt k') h)

lemma pow_val_add {N : ℕ} [NeZero N] {M : Type*} [Monoid M] {x : M} (hx : x ^ N = 1)
    (a b : ZMod N) : x ^ (a + b).val = x ^ a.val * x ^ b.val := by
  rw [ZMod.val_add, ← pow_eq_pow_mod _ hx, pow_add]

/-! ### Phase functions -/

def sfF (a : Fin n) : Bits n → ℂ := fun y => if y a = 1 then Complex.I else 1

def czF (a b : Fin n) : Bits n → ℂ := fun y => if y a = 1 ∧ y b = 1 then -1 else 1

lemma sfF_pow_four (a : Fin n) (y : Bits n) : sfF a y ^ 4 = 1 := by
  simp only [sfF]; split_ifs <;> simp [Complex.I_pow_four]

lemma czF_sq (a b : Fin n) (y : Bits n) : czF a b y ^ 2 = 1 := by
  simp only [czF]; split_ifs <;> simp

def dsmPhase (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2)) : Bits n → ℂ :=
  fun y => (∏ a, sfF a y ^ (s a).val) * ∏ a, ∏ b, (if a < b then czF a b y ^ (M a b).val else 1)

noncomputable def Psi (k : ZMod 8) (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Bits n → ℂ :=
  fun y => w8 k * dsmPhase s M y

/-! ### `Dsm` as a diagonal matrix -/

lemma list_prod_flatMap {α β : Type*} [Monoid β] (l : List α) (f : α → List β) :
    (l.flatMap f).prod = (l.map fun a => (f a).prod).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.prod_append, ih]

lemma list_prod_map_filter {α β : Type*} [Monoid β] (l : List α) (p : α → Bool) (f : α → β) :
    ((l.filter p).map f).prod = (l.map fun a => if p a then f a else 1).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : p a
    · simp [List.filter_cons, h, ih]
    · simp [List.filter_cons, h, ih]

lemma pairsLex_prod {β : Type*} [CommMonoid β] (g : Fin n × Fin n → β) :
    ((pairsLex n).map g).prod = ∏ a, ∏ b, if a < b then g (a, b) else 1 := by
  unfold pairsLex
  rw [List.map_flatMap, list_prod_flatMap, Fin.prod_univ_def]
  congr 1
  apply List.map_congr_left
  intro a _
  rw [List.map_map, list_prod_map_filter, Fin.prod_univ_def]
  congr 1
  apply List.map_congr_left
  intro b _
  simp

lemma list_prod_diag {ι : Type*} (l : List ι) (f : ι → Bits n → ℂ) :
    (l.map fun i => Matrix.diagonal (f i)).prod =
      Matrix.diagonal (fun y => (l.map fun i => f i y).prod) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Matrix.diagonal_mul_diagonal]

lemma Dsm_eq (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Dsm s M = Matrix.diagonal (dsmPhase s M) := by
  unfold Dsm
  have h1 : ∀ i : Fin n, Sq i ^ (s i).val =
      Matrix.diagonal (fun y => sfF i y ^ (s i).val) := by
    intro i; unfold Sq; rw [Matrix.diagonal_pow]; rfl
  have h2 : ∀ p : Fin n × Fin n, CZ p.1 p.2 ^ (M p.1 p.2).val =
      Matrix.diagonal (fun y => czF p.1 p.2 y ^ (M p.1 p.2).val) := by
    intro p; unfold CZ; rw [Matrix.diagonal_pow]; rfl
  simp only [h1, h2]
  rw [list_prod_diag, list_prod_diag, Matrix.diagonal_mul_diagonal]
  congr 1
  funext y
  unfold dsmPhase
  rw [← Fin.prod_univ_def, pairsLex_prod (fun p => czF p.1 p.2 y ^ (M p.1 p.2).val)]

lemma nfOp_eq (k : ZMod 8) (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (x : Bits n) : nfOp k s M x = Matrix.diagonal (Psi k s M) * Xs x := by
  unfold nfOp
  rw [Dsm_eq, ← Matrix.smul_mul, ← Matrix.diagonal_smul]
  rfl

/-! ### The monoid of normal-form phase functions -/

lemma Psi_mul (k k' : ZMod 8) (s s' : Fin n → ZMod 4) (M M' : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Psi k s M * Psi k' s' M' = Psi (k + k') (s + s') (M + M') := by
  funext y
  simp only [Pi.mul_apply, Psi, dsmPhase, w8_add, Pi.add_apply, Matrix.add_apply]
  have hA : ∏ a, sfF a y ^ (s a + s' a).val =
      (∏ a, sfF a y ^ (s a).val) * ∏ a, sfF a y ^ (s' a).val := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun a _ => pow_val_add (sfF_pow_four a y) _ _
  have hB : ∏ a, ∏ b, (if a < b then czF a b y ^ (M a b + M' a b).val else 1) =
      (∏ a, ∏ b, if a < b then czF a b y ^ (M a b).val else 1) *
        ∏ a, ∏ b, if a < b then czF a b y ^ (M' a b).val else 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b _ => ?_
    split_ifs
    · exact pow_val_add (czF_sq a b y) _ _
    · simp
  rw [hA, hB]
  ring

lemma IsSymZD_add {M M' : Matrix (Fin n) (Fin n) (ZMod 2)} (h : IsSymZD M) (h' : IsSymZD M') :
    IsSymZD (M + M') :=
  ⟨h.1.add h'.1, fun i => by simp [h.2 i, h'.2 i]⟩

lemma IsSymZD_zero : IsSymZD (0 : Matrix (Fin n) (Fin n) (ZMod 2)) :=
  ⟨Matrix.isSymm_zero, fun _ => rfl⟩

lemma Psi_zero : Psi (0 : ZMod 8) (0 : Fin n → ZMod 4) 0 = 1 := by
  funext y; simp [Psi, dsmPhase, w8]

def NFSub (n : ℕ) : Submonoid (Bits n → ℂ) where
  carrier := {φ | ∃ k s M, IsSymZD M ∧ φ = Psi k s M}
  mul_mem' := by
    rintro _ _ ⟨k, s, M, hM, rfl⟩ ⟨k', s', M', hM', rfl⟩
    exact ⟨k + k', s + s', M + M', IsSymZD_add hM hM', Psi_mul _ _ _ _ _ _⟩
  one_mem' := ⟨0, 0, 0, IsSymZD_zero, Psi_zero.symm⟩

lemma const_mem : (fun _ : Bits n => ω8) ∈ NFSub n :=
  ⟨1, 0, 0, IsSymZD_zero, by funext y; simp [Psi, dsmPhase, w8, val1_8]⟩

lemma sfF_mem (a : Fin n) : sfF a ∈ NFSub n := by
  refine ⟨0, Pi.single a 1, 0, IsSymZD_zero, ?_⟩
  funext y
  simp only [Psi, dsmPhase, w8, ZMod.val_zero, pow_zero, one_mul, Matrix.zero_apply, ite_self,
    Finset.prod_const_one, mul_one]
  rw [Finset.prod_eq_single a]
  · simp [val1_4]
  · intro b _ hb; simp [Pi.single_apply, hb]
  · intro h; exact absurd (Finset.mem_univ a) h

def Mab (a b : Fin n) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  fun c d => if (c = a ∧ d = b) ∨ (c = b ∧ d = a) then 1 else 0

lemma Mab_symZD {a b : Fin n} (hab : a ≠ b) : IsSymZD (Mab a b) := by
  refine ⟨?_, ?_⟩
  · ext c d
    simp only [Matrix.transpose_apply, Mab]
    have h : ((d = a ∧ c = b) ∨ (d = b ∧ c = a)) ↔ ((c = a ∧ d = b) ∨ (c = b ∧ d = a)) := by
      tauto
    simp only [h]
  · intro c
    simp only [Mab]
    rw [if_neg]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact hab rfl

lemma czF_mem {a b : Fin n} (hab : a < b) : czF a b ∈ NFSub n := by
  refine ⟨0, 0, Mab a b, Mab_symZD hab.ne, ?_⟩
  funext y
  simp only [Psi, dsmPhase, w8, ZMod.val_zero, pow_zero, one_mul, Pi.zero_apply,
    Finset.prod_const_one]
  rw [Finset.prod_eq_single a]
  · rw [Finset.prod_eq_single b]
    · simp [Mab, hab, val1_2]
    · intro d _ hd
      have : Mab a b a d = 0 := by
        simp only [Mab]; rw [if_neg]
        rintro (⟨-, h⟩ | ⟨h, -⟩)
        · exact hd h
        · exact hab.ne h
      simp [this]
    · intro h; exact absurd (Finset.mem_univ b) h
  · intro c _ hc
    apply Finset.prod_eq_one
    intro d _
    split_ifs with hcd
    · have : Mab a b c d = 0 := by
        simp only [Mab]; rw [if_neg]
        rintro (⟨h, -⟩ | ⟨h1, h2⟩)
        · exact hc h
        · rw [h1, h2] at hcd; exact absurd (hab.trans hcd) (lt_irrefl _)
      simp [this]
    · rfl
  · intro h; exact absurd (Finset.mem_univ a) h

lemma sfF_shift_mem (a : Fin n) (x : Bits n) : (fun y => sfF a (y + x)) ∈ NFSub n := by
  rcases zmod2_cases (x a) with hx | hx
  · have : (fun y => sfF a (y + x)) = sfF a := by
      funext y; simp [sfF, hx]
    rw [this]; exact sfF_mem a
  · have : (fun y => sfF a (y + x)) = (fun _ => ω8) ^ 2 * sfF a ^ 3 := by
      funext y
      simp only [Pi.mul_apply, Pi.pow_apply, sfF, Pi.add_apply, hx, omega8_sq]
      rcases zmod2_cases (y a) with h | h
      · simp [h]
      · rw [h, one_add_one_z2]
        have e : Complex.I * Complex.I ^ 3 = 1 := by
          rw [← pow_succ']; exact Complex.I_pow_four
        simp [e]
    rw [this]
    exact (NFSub n).mul_mem (pow_mem const_mem 2) (pow_mem (sfF_mem a) 3)

lemma czF_shift_mem {a b : Fin n} (hab : a < b) (x : Bits n) :
    (fun y => czF a b (y + x)) ∈ NFSub n := by
  have hne : a ≠ b := hab.ne
  have key : (fun y => czF a b (y + x)) = czF a b * (sfF a ^ 2) ^ (x b).val *
      (sfF b ^ 2) ^ (x a).val * ((fun _ => ω8) ^ 4) ^ ((x a).val * (x b).val) := by
    funext y
    simp only [Pi.mul_apply, Pi.pow_apply, czF, sfF, Pi.add_apply, omega8_pow_four]
    rcases zmod2_cases (x a) with h1 | h1 <;> rcases zmod2_cases (x b) with h2 | h2 <;>
    rcases zmod2_cases (y a) with h3 | h3 <;> rcases zmod2_cases (y b) with h4 | h4 <;>
    simp [h1, h2, h3, h4, one_add_one_z2, val1_2]
  rw [key]
  exact mul_mem (mul_mem (mul_mem (czF_mem hab) (pow_mem (pow_mem (sfF_mem a) 2) _))
    (pow_mem (pow_mem (sfF_mem b) 2) _)) (pow_mem (pow_mem const_mem 4) _)

lemma Psi_shift (k : ZMod 8) (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (x : Bits n) :
    (fun y => Psi k s M (y + x)) = (fun _ => ω8) ^ k.val *
      ((∏ a, (fun y => sfF a (y + x)) ^ (s a).val) *
        ∏ a, ∏ b, if a < b then (fun y => czF a b (y + x)) ^ (M a b).val else 1) := by
  funext y
  simp only [Psi, dsmPhase, w8, Pi.mul_apply, Pi.pow_apply, Finset.prod_apply]
  congr 2
  refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => ?_
  split_ifs <;> simp

lemma NF_shift {φ : Bits n → ℂ} (hφ : φ ∈ NFSub n) (x : Bits n) :
    (fun y => φ (y + x)) ∈ NFSub n := by
  obtain ⟨k, s, M, -, rfl⟩ := hφ
  rw [Psi_shift k s M x]
  refine mul_mem (pow_mem const_mem _) (mul_mem (prod_mem fun a _ => pow_mem (sfF_shift_mem a x) _)
    (prod_mem fun a _ => prod_mem fun b _ => ?_))
  split_ifs with hab
  · exact pow_mem (czF_shift_mem hab x) _
  · exact one_mem _

lemma Psi_ne_zero (k : ZMod 8) (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (y : Bits n) : Psi k s M y ≠ 0 := by
  unfold Psi dsmPhase
  refine mul_ne_zero (w8_ne_zero k) (mul_ne_zero ?_ ?_)
  · exact Finset.prod_ne_zero_iff.mpr fun a _ =>
      pow_ne_zero _ (by simp only [sfF]; split_ifs <;> simp [Complex.I_ne_zero])
  · exact Finset.prod_ne_zero_iff.mpr fun a _ => Finset.prod_ne_zero_iff.mpr fun b _ => by
      split_ifs
      · exact pow_ne_zero _ (by simp only [czF]; split_ifs <;> norm_num)
      · exact one_ne_zero

lemma NF_ne_zero {φ : Bits n → ℂ} (hφ : φ ∈ NFSub n) (y : Bits n) : φ y ≠ 0 := by
  obtain ⟨k, s, M, -, rfl⟩ := hφ
  exact Psi_ne_zero k s M y

lemma Psi_pow_eight (k : ZMod 8) (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Psi k s M ^ 8 = 1 := by
  funext y
  simp only [Pi.pow_apply, Pi.one_apply, Psi, dsmPhase, mul_pow, ← Finset.prod_pow]
  have h1 : w8 k ^ 8 = 1 := by
    unfold w8; rw [pow_right_comm, omega8_pow_eight, one_pow]
  have h2 : ∀ a, (sfF a y ^ (s a).val) ^ 8 = 1 := by
    intro a
    rw [pow_right_comm, show (8 : ℕ) = 4 * 2 from rfl, pow_mul, sfF_pow_four, one_pow, one_pow]
  have h3 : ∀ a b, (if a < b then czF a b y ^ (M a b).val else 1) ^ 8 = 1 := by
    intro a b
    split_ifs
    · rw [pow_right_comm, show (8 : ℕ) = 2 * 4 from rfl, pow_mul, czF_sq, one_pow, one_pow]
    · exact one_pow 8
  simp only [h1, h2, h3, Finset.prod_const_one, mul_one]

lemma NF_pow_eight {φ : Bits n → ℂ} (hφ : φ ∈ NFSub n) : φ ^ 8 = 1 := by
  obtain ⟨k, s, M, -, rfl⟩ := hφ
  exact Psi_pow_eight k s M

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

lemma Xs_mulVec (a : Bits n) (ψ : Bits n → ℂ) (z : Bits n) :
    (Xs a).mulVec ψ z = ψ (z + a) := by
  simp only [Matrix.mulVec, dotProduct, Xs, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (z + a)]
  · rw [if_pos]; rw [add_assoc, add_self_bits, add_zero]
  · intro w _ hw
    rw [if_neg]
    intro h; apply hw; rw [h, add_assoc, add_self_bits, add_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma mono_unique {φ φ' : Bits n → ℂ} {x x' : Bits n} (hφ : ∀ y, φ y ≠ 0)
    (h : Matrix.diagonal φ * Xs x = Matrix.diagonal φ' * Xs x') : x = x' ∧ φ = φ' := by
  have key : ∀ y, φ y = φ' y * (if y = y + x + x' then 1 else 0) := by
    intro y
    have := congrFun (congrFun h y) (y + x)
    simp only [Matrix.diagonal_mul, Xs, Matrix.of_apply] at this
    rw [add_assoc y x x, add_self_bits, add_zero, if_pos rfl, mul_one] at this
    exact this
  have hx : x = x' := by
    have h0 := key 0
    by_contra hne
    rw [if_neg, mul_zero] at h0
    · exact hφ 0 h0
    · intro h'
      apply hne
      have h2 : x + x' = 0 := by rw [zero_add] at h'; exact h'.symm
      calc x = x + (x' + x') := by rw [add_self_bits, add_zero]
        _ = (x + x') + x' := by rw [add_assoc]
        _ = x' := by rw [h2, zero_add]
  subst hx
  refine ⟨rfl, funext fun y => ?_⟩
  rw [key y, add_assoc, add_self_bits, add_zero, if_pos rfl, mul_one]

/-! ### Existence of the normal form -/

def NFU (n : ℕ) : Subgroup (Mat n)ˣ where
  carrier := {u | ∃ φ ∈ NFSub n, ∃ x, (u : Mat n) = Matrix.diagonal φ * Xs x}
  mul_mem' := by
    rintro u v ⟨φ, hφ, x, hu⟩ ⟨ψ, hψ, x', hv⟩
    refine ⟨fun w => φ w * ψ (w + x), mul_mem hφ (NF_shift hψ x), x + x', ?_⟩
    rw [Units.val_mul, hu, hv, diag_X_mul]
  one_mem' := ⟨1, one_mem _, 0, by
    rw [Units.val_one, Xs_zero, Matrix.mul_one]; exact Matrix.diagonal_one.symm⟩
  inv_mem' := by
    rintro u ⟨φ, hφ, x, hu⟩
    refine ⟨fun w => (φ ^ 7) (w + x), NF_shift (pow_mem hφ 7) x, x, ?_⟩
    have h8 := NF_pow_eight hφ
    have hV : (u : Mat n) * (Matrix.diagonal (fun w => (φ ^ 7) (w + x)) * Xs x) = 1 := by
      rw [hu, diag_X_mul, add_self_bits, Xs_zero, Matrix.mul_one]
      show Matrix.diagonal (fun w => φ w * (φ ^ 7) (w + x + x)) = 1
      have : (fun w => φ w * (φ ^ 7) (w + x + x)) = fun _ => (1 : ℂ) := by
        funext w
        rw [add_assoc, add_self_bits, add_zero, Pi.pow_apply, ← pow_succ']
        have := congrFun h8 w
        rw [Pi.pow_apply] at this
        exact this
      rw [this, Matrix.diagonal_one]
    calc ((u⁻¹ : (Mat n)ˣ) : Mat n)
        = ((u⁻¹ : (Mat n)ˣ) : Mat n) * ((u : Mat n) *
            (Matrix.diagonal (fun w => (φ ^ 7) (w + x)) * Xs x)) := by
          rw [hV, Matrix.mul_one]
      _ = _ := by
          rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]

lemma DCP_le_NFU : DCPGroup n ≤ NFU n := by
  apply (Subgroup.closure_le _).mpr
  intro u hu
  simp only [Set.mem_setOf_eq, dcpGens] at hu
  rcases hu with h | ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, j, hij, h⟩
  · refine ⟨fun _ => ω8, const_mem, 0, ?_⟩
    rw [h, Xs_zero, Matrix.mul_one, Matrix.smul_one_eq_diagonal]
  · refine ⟨1, one_mem _, eb i, ?_⟩
    rw [h]
    show Xs (eb i) = Matrix.diagonal (fun _ => (1 : ℂ)) * Xs (eb i)
    rw [Matrix.diagonal_one, Matrix.one_mul]
  · refine ⟨sfF i, sfF_mem i, 0, ?_⟩
    rw [h, Xs_zero, Matrix.mul_one]; rfl
  · rcases lt_or_gt_of_ne hij with hlt | hlt
    · refine ⟨czF i j, czF_mem hlt, 0, ?_⟩
      rw [h, Xs_zero, Matrix.mul_one]; rfl
    · refine ⟨czF j i, czF_mem hlt, 0, ?_⟩
      rw [h, Xs_zero, Matrix.mul_one]
      unfold CZ czF
      congr 1
      funext y
      simp only [and_comm]

theorem nf_exists {u : (Mat n)ˣ} (hu : u ∈ DCPGroup n) :
    ∃ k s M x, IsSymZD M ∧ (u : Mat n) = nfOp k s M x := by
  obtain ⟨φ, ⟨k, s, M, hM, rfl⟩, x, hx⟩ := DCP_le_NFU hu
  exact ⟨k, s, M, x, hM, by rw [hx, nfOp_eq]⟩

lemma piX_spec {u : (Mat n)ˣ} (hu : u ∈ DCPGroup n) :
    ∃ φ ∈ NFSub n, (u : Mat n) = Matrix.diagonal φ * Xs (piX (u : Mat n)) := by
  have hex : ∃ x, ∃ k s M, IsSymZD M ∧ (u : Mat n) = nfOp k s M x := by
    obtain ⟨k, s, M, x, hM, h⟩ := nf_exists hu
    exact ⟨x, k, s, M, hM, h⟩
  obtain ⟨k, s, M, hM, h⟩ := Classical.epsilon_spec hex
  refine ⟨Psi k s M, ⟨k, s, M, hM, rfl⟩, ?_⟩
  rw [← nfOp_eq]
  exact h

lemma piX_mul {g h : (Mat n)ˣ} (hg : g ∈ DCPGroup n) (hh : h ∈ DCPGroup n) :
    piX ((g * h : (Mat n)ˣ) : Mat n) = piX (g : Mat n) + piX (h : Mat n) := by
  obtain ⟨φ, -, e1⟩ := piX_spec hg
  obtain ⟨ψ, -, e2⟩ := piX_spec hh
  obtain ⟨χ, hχ, e3⟩ := piX_spec (mul_mem hg hh)
  generalize piX (g : Mat n) = a at e1 ⊢
  generalize piX (h : Mat n) = b at e2 ⊢
  have hgh : ((g * h : (Mat n)ˣ) : Mat n) =
      Matrix.diagonal (fun w => φ w * ψ (w + a)) * Xs (a + b) := by
    rw [Units.val_mul, e1, e2, diag_X_mul]
  exact (mono_unique (NF_ne_zero hχ) (e3.symm.trans hgh)).1

lemma piX_one : piX ((1 : (Mat n)ˣ) : Mat n) = 0 := by
  obtain ⟨χ, hχ, e⟩ := piX_spec (one_mem (DCPGroup n))
  have h1 : ((1 : (Mat n)ˣ) : Mat n) = Matrix.diagonal (fun _ => (1 : ℂ)) * Xs 0 := by
    rw [Units.val_one, Xs_zero, Matrix.mul_one, Matrix.diagonal_one]
  exact (mono_unique (NF_ne_zero hχ) (e.symm.trans h1)).1

lemma XG_mem {G : Subgroup (Mat n)ˣ} (hG : G ≤ DCPGroup n) {v : Bits n} (hv : v ∈ XG G) :
    ∃ g ∈ G, piX (g : Mat n) = v := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    exact ⟨g, hg, rfl⟩
  | zero => exact ⟨1, one_mem G, piX_one⟩
  | add x y _ _ hx hy =>
    obtain ⟨g, hg, rfl⟩ := hx
    obtain ⟨h, hh, rfl⟩ := hy
    exact ⟨g * h, mul_mem hg hh, piX_mul (hG hg) (hG hh)⟩
  | smul c x _ hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    rcases zmod2_cases c with rfl | rfl
    · exact ⟨1, one_mem G, by rw [piX_one, zero_smul]⟩
    · exact ⟨g, hg, by rw [one_smul]⟩

def DiagSub (n : ℕ) : Subgroup (Mat n)ˣ where
  carrier := {u | ∃ d, (u : Mat n) = Matrix.diagonal d}
  mul_mem' := by
    rintro u v ⟨d, hd⟩ ⟨e, he⟩
    exact ⟨fun y => d y * e y, by rw [Units.val_mul, hd, he, Matrix.diagonal_mul_diagonal]⟩
  one_mem' := ⟨fun _ => 1, by rw [Units.val_one, Matrix.diagonal_one]⟩
  inv_mem' := by
    rintro u ⟨d, hd⟩
    exact ⟨Ring.inverse d, by rw [Matrix.coe_units_inv, hd, Matrix.inv_diagonal]⟩

lemma diag_of_mem {δ : (Mat n)ˣ} (h : δ ∈ DiagUnits n) : ∃ d, (δ : Mat n) = Matrix.diagonal d := by
  have hle : DiagUnits n ≤ DiagSub n := by
    apply (Subgroup.closure_le _).mpr
    intro u hu
    exact ⟨(u : Mat n).diag, ((Matrix.isDiag_iff_diagonal_diag _).mp hu).symm⟩
  exact hle h

end P2M_15cb8b7d

open DCPSim

/-- arXiv:2610.06811v1, Corollary 1, p. 12. For `G ≤ D_n`, the set `Σ_Δ(G)` is a (disjoint)
union of cosets of `X(G)`. -/
theorem solution {n : ℕ} (G : Subgroup (Mat n)ˣ) (hG : G ≤ DCPGroup n) :
    ∀ x ∈ SigmaDelta G, ∀ v ∈ XG G, x + v ∈ SigmaDelta G := by
  intro x hx v hv
  obtain ⟨g, hgG, rfl⟩ := P2M_15cb8b7d.XG_mem hG hv
  obtain ⟨φ, -, eg⟩ := P2M_15cb8b7d.piX_spec (hG hgG)
  generalize piX (g : Mat n) = v at eg ⊢
  intro δ hδ
  have hδG : δ ∈ G := (Subgroup.mem_inf.mp hδ).1
  obtain ⟨e, hδe⟩ := P2M_15cb8b7d.diag_of_mem (Subgroup.mem_inf.mp hδ).2
  have hcomm : (g : Mat n) * Matrix.diagonal (fun y => e (y + v)) =
      (δ : Mat n) * (g : Mat n) := by
    rw [eg, hδe, Matrix.mul_assoc, P2M_15cb8b7d.Xs_mul_diagonal, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 2
    funext y
    simp only [add_assoc, P2M_15cb8b7d.add_self_bits, add_zero]
    ring
  have hconj : ((g⁻¹ * δ * g : (Mat n)ˣ) : Mat n) = Matrix.diagonal (fun y => e (y + v)) := by
    rw [Units.val_mul, Units.val_mul, Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  have hmem : g⁻¹ * δ * g ∈ DeltaG G := by
    refine Subgroup.mem_inf.mpr ⟨mul_mem (mul_mem (inv_mem hgG) hδG) hgG,
      Subgroup.subset_closure ?_⟩
    show ((g⁻¹ * δ * g : (Mat n)ˣ) : Mat n).IsDiag
    rw [hconj]; exact Matrix.isDiag_diagonal _
  have h1 := hx _ hmem
  rw [hconj] at h1
  have hev : e (x + v) = 1 := by
    have := congrFun h1 x
    rw [Matrix.mulVec_diagonal] at this
    simpa [ket] using this
  rw [hδe]
  funext y
  rw [Matrix.mulVec_diagonal]
  by_cases hy : y = x + v
  · subst hy; simp [ket, hev]
  · simp [ket, Pi.single_apply, hy]
