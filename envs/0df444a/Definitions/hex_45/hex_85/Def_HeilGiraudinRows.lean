-- Prove2me | Definitions.hex_45.hex_85.Def_HeilGiraudinRows
-- name    : HeilGiraudinRows
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T14:42:32.332001+00:00
-- url     : https://prove2.me/theorems/45854674-ffe9-5837-9652-310060c06cf6
-- title:
--   Heilbronn Giraudin module GiraudinRows
-- statement:
--   Module `GiraudinRows` of the Giraudin Heilbronn family construction (six-level digit design, lift box division by $r^3$), as part of the Heilbronn family theorem upload. Definitions and proved lemmas from mvp593/math heilbronn-triangle, retargeted to Lean v4.33.1 with minimal drift fixes documented in the branch.
-- source:
--   mvp593/math heilbronn-triangle/Submission/GiraudinRows.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (ite/dite renames, prod_le_prod, isClosed_of_discrete, convert fixes).

import Definitions.hex_42.hex_26.Def_HeilDigitDesign
import Definitions.hex_a6.hex_79.Def_HeilGiraudinControlColumn

namespace Heilbronn.Giraudin

open Heilbronn.FrobeniusDigits Heilbronn.Encoding

private theorem sum_three_factors {A B C R : Type*} [Fintype A] [Fintype B]
    [Fintype C] [CommRing R] (f : A → R) (g : B → R) (h : C → R) :
    (∑ a : A, ∑ b : B, ∑ c : C, f a * g b * h c) =
      (∑ a, f a) * (∑ b, g b) * (∑ c, h c) := by
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [← Fintype.sum_mul_sum]

private theorem sum_ite_signed_six {α R : Type*} [Fintype α] [DecidableEq α]
    [AddCommGroup R] (P : α → Prop) [DecidablePred P]
    (a b c d e f : α → R) :
    (∑ x, if P x then a x + b x + c x - d x - e x - f x else 0) =
      (∑ x, if P x then a x else 0) + (∑ x, if P x then b x else 0) +
      (∑ x, if P x then c x else 0) - (∑ x, if P x then d x else 0) -
      (∑ x, if P x then e x else 0) - (∑ x, if P x then f x else 0) := by
  classical
  calc
    (∑ x, if P x then a x + b x + c x - d x - e x - f x else 0) =
        ∑ x, ((if P x then a x else 0) + (if P x then b x else 0) +
          (if P x then c x else 0) - (if P x then d x else 0) -
          (if P x then e x else 0) - (if P x then f x else 0)) := by
      apply Finset.sum_congr rfl
      intro x hx
      by_cases h : P x <;> simp [h]
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-- A choice of the two D6 options and final T7 option in row one. -/
structure Row1Word where
  i₀ : Fin D6₁.length
  i₁ : Fin D6₁.length
  i₂ : Fin T6₁.length
  deriving DecidableEq

def row1WordEquiv : Row1Word ≃ (Fin D6₁.length × Fin D6₁.length × Fin T6₁.length) where
  toFun w := ⟨w.i₀, w.i₁, w.i₂⟩
  invFun a := ⟨a.1, a.2.1, a.2.2⟩
  left_inv w := by cases w; rfl
  right_inv a := by cases a with | mk i b => cases b; rfl

instance : Fintype Row1Word := Fintype.ofEquiv _ row1WordEquiv.symm

/-- A choice of the two D6 options and final T7 option in row two. -/
structure Row2Word where
  i₀ : Fin D6₂.length
  i₁ : Fin D6₂.length
  i₂ : Fin T6₂.length
  deriving DecidableEq

def row2WordEquiv : Row2Word ≃ (Fin D6₂.length × Fin D6₂.length × Fin T6₂.length) where
  toFun w := ⟨w.i₀, w.i₁, w.i₂⟩
  invFun a := ⟨a.1, a.2.1, a.2.2⟩
  left_inv w := by cases w; rfl
  right_inv a := by cases a with | mk i b => cases b; rfl

instance : Fintype Row2Word := Fintype.ofEquiv _ row2WordEquiv.symm

/-- A choice of the two D6 options and final T7 option in row three. -/
structure Row3Word where
  i₀ : Fin D6₃.length
  i₁ : Fin D6₃.length
  i₂ : Fin T6₃.length
  deriving DecidableEq

def row3WordEquiv : Row3Word ≃ (Fin D6₃.length × Fin D6₃.length × Fin T6₃.length) where
  toFun w := ⟨w.i₀, w.i₁, w.i₂⟩
  invFun a := ⟨a.1, a.2.1, a.2.2⟩
  left_inv w := by cases w; rfl
  right_inv a := by cases a with | mk i b => cases b; rfl

instance : Fintype Row3Word := Fintype.ofEquiv _ row3WordEquiv.symm

def rowWordsDigitOptionsEquiv :
    (Row3Word × Row2Word × Row1Word) ≃
      (D6OptionTriple × D6OptionTriple × T6OptionTriple) where
  toFun w :=
    ((w.2.2.i₀, w.2.1.i₀, w.1.i₀),
      ((w.2.2.i₁, w.2.1.i₁, w.1.i₁),
        (w.2.2.i₂, w.2.1.i₂, w.1.i₂)))
  invFun t :=
    (⟨t.1.2.2, t.2.1.2.2, t.2.2.2.2⟩,
      (⟨t.1.2.1, t.2.1.2.1, t.2.2.2.1⟩,
        ⟨t.1.1, t.2.1.1, t.2.2.1⟩))
  left_inv w := by
    rcases w with ⟨w₃, w₂, w₁⟩
    cases w₃
    cases w₂
    cases w₁
    rfl
  right_inv t := by
    rcases t with ⟨d₀, drest⟩
    rcases d₀ with ⟨i₀, irest⟩
    rcases irest with ⟨i₁, i₂⟩
    rcases drest with ⟨d₁, d₂⟩
    rcases d₁ with ⟨j₀, jrest⟩
    rcases jrest with ⟨j₁, j₂⟩
    rcases d₂ with ⟨k₀, krest⟩
    rcases krest with ⟨k₁, k₂⟩
    rfl

theorem sum_row_words_eq_sum_digit_options {R : Type*} [AddCommMonoid R]
    (f : Row3Word → Row2Word → Row1Word → R) :
    (∑ w₃ : Row3Word, ∑ w₂ : Row2Word, ∑ w₁ : Row1Word,
      f w₃ w₂ w₁) =
      ∑ d₀ : D6OptionTriple, ∑ d₁ : D6OptionTriple, ∑ d₂ : T6OptionTriple,
        f (rowWordsDigitOptionsEquiv.symm (d₀, d₁, d₂)).1
          (rowWordsDigitOptionsEquiv.symm (d₀, d₁, d₂)).2.1
          (rowWordsDigitOptionsEquiv.symm (d₀, d₁, d₂)).2.2 := by
  classical
  simp_rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv rowWordsDigitOptionsEquiv
  intro w
  simp

noncomputable def row1DigitPowerExponent (p : ℕ) (w : Row1Word) : ℕ :=
  D6₁[w.i₀].value + D6₁[w.i₁].value * Nat.card (ZMod p) +
    T6₁[w.i₂].value * Nat.card (ZMod p) ^ 2

noncomputable def row2DigitPowerExponent (p : ℕ) (w : Row2Word) : ℕ :=
  D6₂[w.i₀].value + D6₂[w.i₁].value * Nat.card (ZMod p) +
    T6₂[w.i₂].value * Nat.card (ZMod p) ^ 2

noncomputable def row3DigitPowerExponent (p : ℕ) (w : Row3Word) : ℕ :=
  D6₃[w.i₀].value + D6₃[w.i₁].value * Nat.card (ZMod p) +
    T6₃[w.i₂].value * Nat.card (ZMod p) ^ 2

theorem row_word_signed_height_factorization (p : ℕ) [Fact p.Prime]
    (w₁ : Row1Word) (w₂ : Row2Word) (w₃ : Row3Word) :
    (if D6₁[w₁.i₀].height + D6₂[w₂.i₀].height + D6₃[w₃.i₀].height = 5 ∧
        D6₁[w₁.i₁].height + D6₂[w₂.i₁].height + D6₃[w₃.i₁].height = 5 ∧
        T6₁[w₁.i₂].height + T6₂[w₂.i₂].height + T6₃[w₃.i₂].height = 6 then
      (D6₁[w₁.i₀].sign * D6₁[w₁.i₁].sign * T6₁[w₁.i₂].sign : ZMod p) *
      (D6₂[w₂.i₀].sign * D6₂[w₂.i₁].sign * T6₂[w₂.i₂].sign : ZMod p) *
      (D6₃[w₃.i₀].sign * D6₃[w₃.i₁].sign * T6₃[w₃.i₂].sign : ZMod p)
     else 0) =
      (D6_option_weight (w₁.i₀, w₂.i₀, w₃.i₀) : ZMod p) *
      (D6_option_weight (w₁.i₁, w₂.i₁, w₃.i₁) : ZMod p) *
      (T6_option_weight (w₁.i₂, w₂.i₂, w₃.i₂) : ZMod p) := by
  classical
  by_cases h₀ : D6₁[w₁.i₀].height + D6₂[w₂.i₀].height + D6₃[w₃.i₀].height = 5
  by_cases h₁ : D6₁[w₁.i₁].height + D6₂[w₂.i₁].height + D6₃[w₃.i₁].height = 5
  by_cases h₂ : T6₁[w₁.i₂].height + T6₂[w₂.i₂].height + T6₃[w₃.i₂].height = 6
  all_goals simp_all [D6_option_weight, T6_option_weight] <;> ring

def row1Position (w : Row1Word) (μ : Fin 3) : ℕ :=
  μ.val + 5 * D6₁[w.i₀].height + 30 * D6₁[w.i₁].height +
    180 * T6₁[w.i₂].height

def row2Position (w : Row2Word) (ν : Fin 3) : ℕ :=
  ν.val + 5 * D6₂[w.i₀].height + 30 * D6₂[w.i₁].height +
    180 * T6₂[w.i₂].height

def row3Position (w : Row3Word) (s : Fin 5) : ℕ :=
  (4 - s.val) + 5 * D6₃[w.i₀].height + 30 * D6₃[w.i₁].height +
    180 * T6₃[w.i₂].height

theorem row1_power_digit_factorization (p : ℕ) [Fact p.Prime]
    (x : GaloisField p 3) (w : Row1Word) :
    x ^ row1DigitPowerExponent p w =
      x ^ D6₁[w.i₀].value *
        (x ^ (p : ℕ)) ^ D6₁[w.i₁].value *
        (x ^ ((p : ℕ) ^ 2)) ^ T6₁[w.i₂].value := by
  simp [row1DigitPowerExponent, pow_add, pow_mul, Nat.mul_comm]

theorem row2_power_digit_factorization (p : ℕ) [Fact p.Prime]
    (x : GaloisField p 3) (w : Row2Word) :
    x ^ row2DigitPowerExponent p w =
      x ^ D6₂[w.i₀].value *
        (x ^ (p : ℕ)) ^ D6₂[w.i₁].value *
        (x ^ ((p : ℕ) ^ 2)) ^ T6₂[w.i₂].value := by
  simp [row2DigitPowerExponent, pow_add, pow_mul, Nat.mul_comm]

theorem row3_power_digit_factorization (p : ℕ) [Fact p.Prime]
    (x : GaloisField p 3) (w : Row3Word) :
    x ^ row3DigitPowerExponent p w =
      x ^ D6₃[w.i₀].value *
        (x ^ (p : ℕ)) ^ D6₃[w.i₁].value *
        (x ^ ((p : ℕ) ^ 2)) ^ T6₃[w.i₂].value := by
  simp [row3DigitPowerExponent, pow_add, pow_mul, Nat.mul_comm]

theorem row1_position_bound_actual (w : Row1Word) (μ : Fin 3) :
    row1Position w μ ≤ 862 := by
  simpa [row1Position] using row1_position_bound μ w.i₀ w.i₁ w.i₂

theorem row2_position_bound_actual (w : Row2Word) (ν : Fin 3) :
    row2Position w ν ≤ 972 := by
  simpa [row2Position] using row2_position_bound ν w.i₀ w.i₁ w.i₂

theorem row3_position_bound_actual (w : Row3Word) (s : Fin 5) :
    row3Position w s ≤ 864 := by
  simpa [row3Position] using row3_position_bound s w.i₀ w.i₁ w.i₂

theorem row1_position_in_window (w : Row1Word) (μ : Fin 3) :
    row1Position w μ < 1260 := by
  have h := row1_position_bound_actual w μ
  omega

theorem row2_position_in_window (w : Row2Word) (ν : Fin 3) :
    row2Position w ν < 1260 := by
  have h := row2_position_bound_actual w ν
  omega

theorem row3_position_in_window (w : Row3Word) (s : Fin 5) :
    row3Position w s < 1260 := by
  have h := row3_position_bound_actual w s
  omega

noncomputable def row1Term (p : ℕ) [Fact p.Prime]
    (x : GaloisField p 3) (w : Row1Word) (μ : Fin 3) : ZMod p :=
  (D6₁[w.i₀].sign * D6₁[w.i₁].sign * T6₁[w.i₂].sign : ZMod p) *
    (galoisField3Basis p).repr (x ^ row1DigitPowerExponent p w) μ

noncomputable def row2Term (p : ℕ) [Fact p.Prime]
    (x : GaloisField p 3) (w : Row2Word) (ν : Fin 3) : ZMod p :=
  (D6₂[w.i₀].sign * D6₂[w.i₁].sign * T6₂[w.i₂].sign : ZMod p) *
    (galoisField3Basis p).repr (x ^ row2DigitPowerExponent p w) ν

noncomputable def row3Term (p : ℕ) [Fact p.Prime]
    (x : GaloisField p 3) (w : Row3Word) (s : Fin 5) : ZMod p :=
  (D6₃[w.i₀].sign * D6₃[w.i₁].sign * T6₃[w.i₂].sign : ZMod p) *
    Algebra.trace (ZMod p) (GaloisField p 3)
      ((galoisField3PowerBasis p).gen ^ s.val *
        x ^ row3DigitPowerExponent p w)

theorem row1Term_powerBasis_digits (p : ℕ) [Fact p.Prime]
    (x : GaloisField p 3) (w : Row1Word) (μ : Fin 3) :
    row1Term p x w μ =
      (D6₁[w.i₀].sign * D6₁[w.i₁].sign * T6₁[w.i₂].sign : ZMod p) *
        (galoisField3PowerBasis p).basis.repr
          (x ^ D6₁[w.i₀].value * (x ^ (p : ℕ)) ^ D6₁[w.i₁].value *
            (x ^ ((p : ℕ) ^ 2)) ^ T6₁[w.i₂].value)
          ((finCongr (galoisField3PowerBasis_dim p)).symm μ) := by
  rw [row1Term, row1_power_digit_factorization,
    galoisField3Basis_repr_eq_powerBasis_repr]

theorem row2Term_powerBasis_digits (p : ℕ) [Fact p.Prime]
    (x : GaloisField p 3) (w : Row2Word) (ν : Fin 3) :
    row2Term p x w ν =
      (D6₂[w.i₀].sign * D6₂[w.i₁].sign * T6₂[w.i₂].sign : ZMod p) *
        (galoisField3PowerBasis p).basis.repr
          (x ^ D6₂[w.i₀].value * (x ^ (p : ℕ)) ^ D6₂[w.i₁].value *
            (x ^ ((p : ℕ) ^ 2)) ^ T6₂[w.i₂].value)
          ((finCongr (galoisField3PowerBasis_dim p)).symm ν) := by
  rw [row2Term, row2_power_digit_factorization,
    galoisField3Basis_repr_eq_powerBasis_repr]

theorem row3Term_powerBasis_digits (p : ℕ) [Fact p.Prime]
    (x : GaloisField p 3) (w : Row3Word) (s : Fin 5) :
    row3Term p x w s =
      (D6₃[w.i₀].sign * D6₃[w.i₁].sign * T6₃[w.i₂].sign : ZMod p) *
        Algebra.trace (ZMod p) (GaloisField p 3)
          ((galoisField3PowerBasis p).gen ^ s.val *
            (x ^ D6₃[w.i₀].value * (x ^ (p : ℕ)) ^ D6₃[w.i₁].value *
              (x ^ ((p : ℕ) ^ 2)) ^ T6₃[w.i₂].value)) := by
  rw [row3Term, row3_power_digit_factorization]

theorem row_word_trace_convolution (p : ℕ) [Fact p.Prime]
    (x y z : GaloisField p 3) (w₁ : Row1Word) (w₂ : Row2Word) (w₃ : Row3Word) :
    (∑ s : Fin 5, ∑ ν : Fin 3, ∑ μ : Fin 3,
      if μ.val + ν.val = s.val then
        row1Term p x w₁ μ * row2Term p y w₂ ν * row3Term p z w₃ s
      else 0) =
      (D6₁[w₁.i₀].sign * D6₁[w₁.i₁].sign * T6₁[w₁.i₂].sign : ZMod p) *
      (D6₂[w₂.i₀].sign * D6₂[w₂.i₁].sign * T6₂[w₂.i₂].sign : ZMod p) *
      (D6₃[w₃.i₀].sign * D6₃[w₃.i₁].sign * T6₃[w₃.i₂].sign : ZMod p) *
      Algebra.trace (ZMod p) (GaloisField p 3)
        ((x ^ row1DigitPowerExponent p w₁) *
         (y ^ row2DigitPowerExponent p w₂) *
         (z ^ row3DigitPowerExponent p w₃)) := by
  let a := x ^ row1DigitPowerExponent p w₁
  let b := y ^ row2DigitPowerExponent p w₂
  let c := z ^ row3DigitPowerExponent p w₃
  let e₁ : ZMod p := D6₁[w₁.i₀].sign * D6₁[w₁.i₁].sign * T6₁[w₁.i₂].sign
  let e₂ : ZMod p := D6₂[w₂.i₀].sign * D6₂[w₂.i₁].sign * T6₂[w₂.i₂].sign
  let e₃ : ZMod p := D6₃[w₃.i₀].sign * D6₃[w₃.i₁].sign * T6₃[w₃.i₂].sign
  have h₁ (μ : Fin 3) : row1Term p x w₁ μ = e₁ * (galoisField3Basis p).repr a μ := by
    rw [row1Term_powerBasis_digits, ← galoisField3Basis_repr_eq_powerBasis_repr,
      ← row1_power_digit_factorization]
  have h₂ (ν : Fin 3) : row2Term p y w₂ ν = e₂ * (galoisField3Basis p).repr b ν := by
    rw [row2Term_powerBasis_digits, ← galoisField3Basis_repr_eq_powerBasis_repr,
      ← row2_power_digit_factorization]
  have h₃ (s : Fin 5) : row3Term p z w₃ s = e₃ *
      Algebra.trace (ZMod p) (GaloisField p 3)
        ((galoisField3PowerBasis p).gen ^ s.val * c) := by
    rw [row3Term_powerBasis_digits, ← row3_power_digit_factorization]
  have hfactor (s : Fin 5) (ν μ : Fin 3) :
      (if μ.val + ν.val = s.val then
        (e₁ * (galoisField3Basis p).repr a μ) *
          (e₂ * (galoisField3Basis p).repr b ν) *
          (e₃ * Algebra.trace (ZMod p) (GaloisField p 3)
            ((galoisField3PowerBasis p).gen ^ s.val * c))
       else 0) =
      (e₁ * e₂ * e₃) *
        (if μ.val + ν.val = s.val then
          (galoisField3Basis p).repr a μ * (galoisField3Basis p).repr b ν *
            Algebra.trace (ZMod p) (GaloisField p 3)
              ((galoisField3PowerBasis p).gen ^ s.val * c)
         else 0) := by
    by_cases h : μ.val + ν.val = s.val <;> simp [h]
    ring
  simp_rw [h₁, h₂, h₃, hfactor]
  simp_rw [← Finset.mul_sum]
  rw [galoisField3_source_trace_indexed_convolution]

theorem row1_position_zero_indices (w : Row1Word) (μ : Fin 3)
    (h : row1Position w μ = 0) :
    μ.val = 0 ∧ w.i₀.val = 3 ∧ w.i₁.val = 3 ∧ w.i₂.val = 2 := by
  exact row1_zero_position_labels μ w.i₀ w.i₁ w.i₂ h

theorem row2_position_zero_impossible (w : Row2Word) (ν : Fin 3)
    (h : row2Position w ν = 0) : False :=
  row2_zero_position_impossible ν w.i₀ w.i₁ w.i₂ h

theorem row3_position_zero_indices (w : Row3Word) (s : Fin 5)
    (h : row3Position w s = 0) :
    s.val = 4 ∧ w.i₀.val = 3 ∧ w.i₁.val = 3 ∧ w.i₂.val = 3 := by
  exact row3_zero_position_labels s w.i₀ w.i₁ w.i₂ h

theorem row1_term_at_zero (p : ℕ) [Fact p.Prime]
    (x : GaloisField p 3) (w : Row1Word) (μ : Fin 3)
    (h : row1Position w μ = 0) :
    row1Term p x w μ = Algebra.norm (ZMod p) x ^ 2 := by
  obtain ⟨hμ, hi₀, hi₁, hi₂⟩ := row1_position_zero_indices w μ h
  have hμ' : μ = 0 := Fin.ext hμ
  have hi₀' : w.i₀ = ⟨3, by decide⟩ := Fin.ext hi₀
  have hi₁' : w.i₁ = ⟨3, by decide⟩ := Fin.ext hi₁
  have hi₂' : w.i₂ = ⟨2, by decide⟩ := Fin.ext hi₂
  subst μ
  rcases w with ⟨i₀, i₁, i₂⟩
  simp at hi₀' hi₁' hi₂'
  subst i₀
  subst i₁
  subst i₂
  simpa [row1Term, row1DigitPowerExponent, D6₁, T6₁, Nat.card_zmod] using
    galoisField3_top_digit_coordinate_zero p x

theorem row3_term_at_zero (p : ℕ) [Fact p.Prime]
    (x : GaloisField p 3) (w : Row3Word) (s : Fin 5)
    (h : row3Position w s = 0) :
    row3Term p x w s = -(Algebra.norm (ZMod p) x ^ 2 *
      Algebra.trace (ZMod p) (GaloisField p 3)
        ((galoisField3PowerBasis p).gen ^ 4)) := by
  obtain ⟨hs, hi₀, hi₁, hi₂⟩ := row3_position_zero_indices w s h
  have hs' : s = 4 := Fin.ext hs
  have hi₀' : w.i₀ = ⟨3, by decide⟩ := Fin.ext hi₀
  have hi₁' : w.i₁ = ⟨3, by decide⟩ := Fin.ext hi₁
  have hi₂' : w.i₂ = ⟨3, by decide⟩ := Fin.ext hi₂
  subst s
  rcases w with ⟨i₀, i₁, i₂⟩
  simp at hi₀' hi₁' hi₂'
  subst i₀
  subst i₁
  subst i₂
  simpa [row3Term, row3DigitPowerExponent, D6₃, T6₃, Nat.card_zmod] using
    galoisField3_row3_zero_term p x

noncomputable def row1Residue (p : ℕ) [Fact p.Prime]
    (x : GaloisField p 3) (v : ℕ) : ZMod p :=
  ∑ z : Row1Word × Fin 3,
    if row1Position z.1 z.2 = v then row1Term p x z.1 z.2 else 0

noncomputable def row2OrdinaryResidue (p : ℕ) [Fact p.Prime]
    (x : GaloisField p 3) (v : ℕ) : ZMod p :=
  ∑ z : Row2Word × Fin 3,
    if row2Position z.1 z.2 = v then row2Term p x z.1 z.2 else 0

noncomputable def row2Residue (p : ℕ) [Fact p.Prime]
    (x : GaloisField p 3) (v : ℕ) : ZMod p :=
  row2OrdinaryResidue p x v +
    if v = 0 then (galoisField3Basis p).repr x 0 * Algebra.norm (ZMod p) x ^ 2 else 0

noncomputable def row3Residue (p : ℕ) [Fact p.Prime]
    (x : GaloisField p 3) (v : ℕ) : ZMod p :=
  ∑ z : Row3Word × Fin 5,
    if row3Position z.1 z.2 = v then row3Term p x z.1 z.2 else 0

def row1ZeroIndex : Row1Word × Fin 3 :=
  (⟨⟨3, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩⟩, 0)

def row3ZeroIndex : Row3Word × Fin 5 :=
  (⟨⟨3, by decide⟩, ⟨3, by decide⟩, ⟨3, by decide⟩⟩, 4)

theorem row1_zero_index_position :
    row1Position row1ZeroIndex.1 row1ZeroIndex.2 = 0 := by
  norm_num [row1ZeroIndex, row1Position, D6₁, T6₁]

theorem row3_zero_index_position :
    row3Position row3ZeroIndex.1 row3ZeroIndex.2 = 0 := by
  norm_num [row3ZeroIndex, row3Position, D6₃, T6₃]

theorem row1_zero_index_unique (z : Row1Word × Fin 3)
    (h : row1Position z.1 z.2 = 0) : z = row1ZeroIndex := by
  rcases z with ⟨w, μ⟩
  rcases w with ⟨i₀, i₁, i₂⟩
  obtain ⟨hμ, hi₀, hi₁, hi₂⟩ := row1_zero_position_labels μ i₀ i₁ i₂ h
  have hm : μ = 0 := Fin.ext hμ
  have h₀ : i₀ = ⟨3, by decide⟩ := Fin.ext hi₀
  have h₁ : i₁ = ⟨3, by decide⟩ := Fin.ext hi₁
  have h₂ : i₂ = ⟨2, by decide⟩ := Fin.ext hi₂
  subst μ
  subst i₀
  subst i₁
  subst i₂
  rfl

theorem row3_zero_index_unique (z : Row3Word × Fin 5)
    (h : row3Position z.1 z.2 = 0) : z = row3ZeroIndex := by
  rcases z with ⟨w, s⟩
  rcases w with ⟨i₀, i₁, i₂⟩
  obtain ⟨hs, hi₀, hi₁, hi₂⟩ := row3_zero_position_labels s i₀ i₁ i₂ h
  have hm : s = 4 := Fin.ext hs
  have h₀ : i₀ = ⟨3, by decide⟩ := Fin.ext hi₀
  have h₁ : i₁ = ⟨3, by decide⟩ := Fin.ext hi₁
  have h₂ : i₂ = ⟨3, by decide⟩ := Fin.ext hi₂
  subst s
  subst i₀
  subst i₁
  subst i₂
  rfl

private theorem sum_if_unique {α R : Type*} [Fintype α] [DecidableEq α]
    [AddCommMonoid R] (P : α → Prop) [DecidablePred P] (a : α)
    (ha : P a) (hu : ∀ b, P b → b = a) (f : α → R) :
    (∑ b : α, if P b then f b else 0) = f a := by
  classical
  rw [Fintype.sum_eq_single a]
  · simp [ha]
  · intro b hba
    have hn : ¬ P b := fun hp => hba (hu b hp)
    simp [hn]

theorem row1_zero_residue (p : ℕ) [Fact p.Prime]
    (x : GaloisField p 3) : row1Residue p x 0 = Algebra.norm (ZMod p) x ^ 2 := by
  rw [row1Residue]
  rw [sum_if_unique (fun z => row1Position z.1 z.2 = 0) row1ZeroIndex
    row1_zero_index_position (fun z hz => row1_zero_index_unique z hz)
    (fun z => row1Term p x z.1 z.2)]
  exact row1_term_at_zero p x row1ZeroIndex.1 row1ZeroIndex.2
    row1_zero_index_position

set_option maxRecDepth 10000 in
theorem row2_zero_residue (p : ℕ) [Fact p.Prime]
    (x : GaloisField p 3) : row2Residue p x 0 =
      (galoisField3Basis p).repr x 0 * Algebra.norm (ZMod p) x ^ 2 := by
  rw [row2Residue]
  have hz : row2OrdinaryResidue p x 0 = 0 := by
    unfold row2OrdinaryResidue
    apply Finset.sum_eq_zero
    intro z hz
    by_cases hp : row2Position z.1 z.2 = 0
    · exact (row2_position_zero_impossible z.1 z.2 hp).elim
    · simp [hp]
  rw [hz]
  simp

theorem row3_zero_residue (p : ℕ) [Fact p.Prime]
    (x : GaloisField p 3) : row3Residue p x 0 =
      -(Algebra.norm (ZMod p) x ^ 2 *
        Algebra.trace (ZMod p) (GaloisField p 3)
          ((galoisField3PowerBasis p).gen ^ 4)) := by
  rw [row3Residue]
  rw [sum_if_unique (fun z => row3Position z.1 z.2 = 0) row3ZeroIndex
    row3_zero_index_position (fun z hz => row3_zero_index_unique z hz)
    (fun z => row3Term p x z.1 z.2)]
  exact row3_term_at_zero p x row3ZeroIndex.1 row3ZeroIndex.2
    row3_zero_index_position

noncomputable def sourceZeroPositionMatrix (p : ℕ) [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) : Matrix (Fin 3) (Fin 3) (ZMod p) :=
  fun i j => if i = 0 then row1Residue p (x j) 0 else
    if i = 1 then row2Residue p (x j) 0 else row3Residue p (x j) 0

theorem source_zero_position_matrix_eq (p : ℕ) [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) :
    sourceZeroPositionMatrix p x = galoisField3ZeroPositionMatrix p x := by
  ext i j
  fin_cases i
  all_goals simp [sourceZeroPositionMatrix, galoisField3ZeroPositionMatrix,
    galoisField3ZeroPositionEntry, row1_zero_residue, row2_zero_residue,
    row3_zero_residue, galoisField3Phi]
  all_goals ring

theorem source_zero_position_det (p : ℕ) [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) : (sourceZeroPositionMatrix p x).det = 0 := by
  rw [source_zero_position_matrix_eq]
  exact galoisField3_zero_position_det p x

theorem row_triple_target_select (w₁ : Row1Word) (μ : Fin 3)
    (w₂ : Row2Word) (ν : Fin 3) (w₃ : Row3Word) (s : Fin 5)
    (hpos : row1Position w₁ μ + row2Position w₂ ν + row3Position w₃ s = 1259) :
    μ.val + ν.val = s.val ∧
      D6₁[w₁.i₀].height + D6₂[w₂.i₀].height + D6₃[w₃.i₀].height = 5 ∧
      D6₁[w₁.i₁].height + D6₂[w₂.i₁].height + D6₃[w₃.i₁].height = 5 ∧
      T6₁[w₁.i₂].height + T6₂[w₂.i₂].height + T6₃[w₃.i₂].height = 6 := by
  let h₀ := D6₁[w₁.i₀].height + D6₂[w₂.i₀].height + D6₃[w₃.i₀].height
  let h₁ := D6₁[w₁.i₁].height + D6₂[w₂.i₁].height + D6₃[w₃.i₁].height
  let h₂ := T6₁[w₁.i₂].height + T6₂[w₂.i₂].height + T6₃[w₃.i₂].height
  have hh₀ : |(h₀ : ℤ) - 5| ≤ 5 := by
    simpa [h₀, Nat.cast_add, add_assoc] using
      D6_height_deviation w₁.i₀ w₂.i₀ w₃.i₀
  have hh₁ : |(h₁ : ℤ) - 5| ≤ 5 := by
    simpa [h₁, Nat.cast_add, add_assoc] using
      D6_height_deviation w₁.i₁ w₂.i₁ w₃.i₁
  have hμ : μ.val ≤ 2 := by omega
  have hν : ν.val ≤ 2 := by omega
  have hs : s.val ≤ 4 := by omega
  have hpos' : μ.val + ν.val + (4 - s.val) + 5*h₀ + 30*h₁ + 180*h₂ = 1259 := by
    dsimp [row1Position, row2Position, row3Position] at hpos
    dsimp [h₀, h₁, h₂]
    omega
  have hsel := select_design_positions μ.val ν.val s.val h₀ h₁ h₂
    hμ hν hs hh₀ hh₁ hpos'
  simpa [h₀, h₁, h₂] using hsel

theorem row_triple_target_select_iff (w₁ : Row1Word) (μ : Fin 3)
    (w₂ : Row2Word) (ν : Fin 3) (w₃ : Row3Word) (s : Fin 5) :
    row1Position w₁ μ + row2Position w₂ ν + row3Position w₃ s = 1259 ↔
      μ.val + ν.val = s.val ∧
      D6₁[w₁.i₀].height + D6₂[w₂.i₀].height + D6₃[w₃.i₀].height = 5 ∧
      D6₁[w₁.i₁].height + D6₂[w₂.i₁].height + D6₃[w₃.i₁].height = 5 ∧
      T6₁[w₁.i₂].height + T6₂[w₂.i₂].height + T6₃[w₃.i₂].height = 6 := by
  constructor
  · exact row_triple_target_select w₁ μ w₂ ν w₃ s
  · rintro ⟨htrace, h₀, h₁, h₂⟩
    simp only [row1Position, row2Position, row3Position]
    omega

theorem row_word_selected_trace_convolution (p : ℕ) [Fact p.Prime]
    (x y z : GaloisField p 3) (w₁ : Row1Word) (w₂ : Row2Word) (w₃ : Row3Word) :
    (∑ s : Fin 5, ∑ ν : Fin 3, ∑ μ : Fin 3,
      if row1Position w₁ μ + row2Position w₂ ν + row3Position w₃ s = 1259 then
        row1Term p x w₁ μ * row2Term p y w₂ ν * row3Term p z w₃ s
      else 0) =
      if D6₁[w₁.i₀].height + D6₂[w₂.i₀].height + D6₃[w₃.i₀].height = 5 ∧
          D6₁[w₁.i₁].height + D6₂[w₂.i₁].height + D6₃[w₃.i₁].height = 5 ∧
          T6₁[w₁.i₂].height + T6₂[w₂.i₂].height + T6₃[w₃.i₂].height = 6 then
        (D6₁[w₁.i₀].sign * D6₁[w₁.i₁].sign * T6₁[w₁.i₂].sign : ZMod p) *
        (D6₂[w₂.i₀].sign * D6₂[w₂.i₁].sign * T6₂[w₂.i₂].sign : ZMod p) *
        (D6₃[w₃.i₀].sign * D6₃[w₃.i₁].sign * T6₃[w₃.i₂].sign : ZMod p) *
        Algebra.trace (ZMod p) (GaloisField p 3)
          ((x ^ row1DigitPowerExponent p w₁) *
           (y ^ row2DigitPowerExponent p w₂) *
           (z ^ row3DigitPowerExponent p w₃))
      else 0 := by
  classical
  simp_rw [row_triple_target_select_iff]
  by_cases h :
      D6₁[w₁.i₀].height + D6₂[w₂.i₀].height + D6₃[w₃.i₀].height = 5 ∧
      D6₁[w₁.i₁].height + D6₂[w₂.i₁].height + D6₃[w₃.i₁].height = 5 ∧
      T6₁[w₁.i₂].height + T6₂[w₂.i₂].height + T6₃[w₃.i₂].height = 6
  · simp_rw [h, and_true]
    rw [row_word_trace_convolution]
    simp
  · have hcond (s : Fin 5) (ν μ : Fin 3) :
        ¬ (μ.val + ν.val = s.val ∧
          D6₁[w₁.i₀].height + D6₂[w₂.i₀].height + D6₃[w₃.i₀].height = 5 ∧
          D6₁[w₁.i₁].height + D6₂[w₂.i₁].height + D6₃[w₃.i₁].height = 5 ∧
          T6₁[w₁.i₂].height + T6₂[w₂.i₂].height + T6₃[w₃.i₂].height = 6) := by
      intro hh
      exact h hh.2
    have hz (s : Fin 5) (ν μ : Fin 3) :
        (if μ.val + ν.val = s.val ∧
            D6₁[w₁.i₀].height + D6₂[w₂.i₀].height + D6₃[w₃.i₀].height = 5 ∧
            D6₁[w₁.i₁].height + D6₂[w₂.i₁].height + D6₃[w₃.i₁].height = 5 ∧
            T6₁[w₁.i₂].height + T6₂[w₂.i₂].height + T6₃[w₃.i₂].height = 6 then
          row1Term p x w₁ μ * row2Term p y w₂ ν * row3Term p z w₃ s
         else 0) = 0 := by
      by_cases hc : μ.val + ν.val = s.val ∧
          D6₁[w₁.i₀].height + D6₂[w₂.i₀].height + D6₃[w₃.i₀].height = 5 ∧
          D6₁[w₁.i₁].height + D6₂[w₂.i₁].height + D6₃[w₃.i₁].height = 5 ∧
          T6₁[w₁.i₂].height + T6₂[w₂.i₂].height + T6₃[w₃.i₂].height = 6
      · exact (hcond s ν μ hc).elim
      · rw [if_neg hc]
    simp_rw [hz]
    simp only [Finset.sum_const_zero]
    rw [if_neg h]

theorem all_words_selected_trace_convolution (p : ℕ) [Fact p.Prime]
    (x y z : GaloisField p 3) :
    (∑ w₃ : Row3Word, ∑ w₂ : Row2Word, ∑ w₁ : Row1Word,
      ∑ s : Fin 5, ∑ ν : Fin 3, ∑ μ : Fin 3,
        if row1Position w₁ μ + row2Position w₂ ν + row3Position w₃ s = 1259 then
          row1Term p x w₁ μ * row2Term p y w₂ ν * row3Term p z w₃ s
        else 0) =
    ∑ w₃ : Row3Word, ∑ w₂ : Row2Word, ∑ w₁ : Row1Word,
      if D6₁[w₁.i₀].height + D6₂[w₂.i₀].height + D6₃[w₃.i₀].height = 5 ∧
          D6₁[w₁.i₁].height + D6₂[w₂.i₁].height + D6₃[w₃.i₁].height = 5 ∧
          T6₁[w₁.i₂].height + T6₂[w₂.i₂].height + T6₃[w₃.i₂].height = 6 then
        (D6₁[w₁.i₀].sign * D6₁[w₁.i₁].sign * T6₁[w₁.i₂].sign : ZMod p) *
        (D6₂[w₂.i₀].sign * D6₂[w₂.i₁].sign * T6₂[w₂.i₂].sign : ZMod p) *
        (D6₃[w₃.i₀].sign * D6₃[w₃.i₁].sign * T6₃[w₃.i₂].sign : ZMod p) *
        Algebra.trace (ZMod p) (GaloisField p 3)
          ((x ^ row1DigitPowerExponent p w₁) *
           (y ^ row2DigitPowerExponent p w₂) *
           (z ^ row3DigitPowerExponent p w₃))
      else 0 := by
  classical
  simp_rw [row_word_selected_trace_convolution]

theorem row_word_selected_det_as_signed_convolution (p : ℕ) [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (w₁ : Row1Word) (w₂ : Row2Word)
    (w₃ : Row3Word) :
    (∑ s : Fin 5, ∑ ν : Fin 3, ∑ μ : Fin 3,
      if row1Position w₁ μ + row2Position w₂ ν + row3Position w₃ s = 1259 then
        (Matrix.of (fun i j : Fin 3 =>
          if i = 0 then row1Term p (x j) w₁ μ else
          if i = 1 then row2Term p (x j) w₂ ν else row3Term p (x j) w₃ s)).det
      else 0) =
    ∑ s : Fin 5, ∑ ν : Fin 3, ∑ μ : Fin 3,
      if row1Position w₁ μ + row2Position w₂ ν + row3Position w₃ s = 1259 then
        row1Term p (x 0) w₁ μ * row2Term p (x 1) w₂ ν * row3Term p (x 2) w₃ s +
        row1Term p (x 1) w₁ μ * row2Term p (x 2) w₂ ν * row3Term p (x 0) w₃ s +
        row1Term p (x 2) w₁ μ * row2Term p (x 0) w₂ ν * row3Term p (x 1) w₃ s -
        row1Term p (x 2) w₁ μ * row2Term p (x 1) w₂ ν * row3Term p (x 0) w₃ s -
        row1Term p (x 1) w₁ μ * row2Term p (x 0) w₂ ν * row3Term p (x 2) w₃ s -
        row1Term p (x 0) w₁ μ * row2Term p (x 2) w₂ ν * row3Term p (x 1) w₃ s
      else 0 := by
  classical
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro ν hν
  apply Finset.sum_congr rfl
  intro μ hμ
  by_cases h : row1Position w₁ μ + row2Position w₂ ν + row3Position w₃ s = 1259
  · simp [h, Matrix.det_fin_three, Matrix.of_apply]
    ring
  · simp [h]

noncomputable def rowWordSelectedProductConvolution (p : ℕ) [Fact p.Prime]
    (a b c : GaloisField p 3) (w₁ : Row1Word) (w₂ : Row2Word)
    (w₃ : Row3Word) : ZMod p :=
  ∑ s : Fin 5, ∑ ν : Fin 3, ∑ μ : Fin 3,
    if row1Position w₁ μ + row2Position w₂ ν + row3Position w₃ s = 1259 then
      row1Term p a w₁ μ * row2Term p b w₂ ν * row3Term p c w₃ s
    else 0

theorem row_word_selected_det_trace_alternation (p : ℕ) [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (w₁ : Row1Word) (w₂ : Row2Word)
    (w₃ : Row3Word) :
    (∑ s : Fin 5, ∑ ν : Fin 3, ∑ μ : Fin 3,
      if row1Position w₁ μ + row2Position w₂ ν + row3Position w₃ s = 1259 then
        (Matrix.of (fun i j : Fin 3 =>
          if i = 0 then row1Term p (x j) w₁ μ else
          if i = 1 then row2Term p (x j) w₂ ν else row3Term p (x j) w₃ s)).det
      else 0) =
      rowWordSelectedProductConvolution p (x 0) (x 1) (x 2) w₁ w₂ w₃ +
      rowWordSelectedProductConvolution p (x 1) (x 2) (x 0) w₁ w₂ w₃ +
      rowWordSelectedProductConvolution p (x 2) (x 0) (x 1) w₁ w₂ w₃ -
      rowWordSelectedProductConvolution p (x 2) (x 1) (x 0) w₁ w₂ w₃ -
      rowWordSelectedProductConvolution p (x 1) (x 0) (x 2) w₁ w₂ w₃ -
      rowWordSelectedProductConvolution p (x 0) (x 2) (x 1) w₁ w₂ w₃ := by
  classical
  rw [row_word_selected_det_as_signed_convolution]
  simp only [rowWordSelectedProductConvolution]
  simp_rw [← Fintype.sum_prod_type']
  exact sum_ite_signed_six
    (P := fun t : Fin 5 × Fin 3 × Fin 3 =>
      row1Position w₁ t.2.2 + row2Position w₂ t.2.1 + row3Position w₃ t.1 = 1259)
    (fun t => row1Term p (x 0) w₁ t.2.2 * row2Term p (x 1) w₂ t.2.1 * row3Term p (x 2) w₃ t.1)
    (fun t => row1Term p (x 1) w₁ t.2.2 * row2Term p (x 2) w₂ t.2.1 * row3Term p (x 0) w₃ t.1)
    (fun t => row1Term p (x 2) w₁ t.2.2 * row2Term p (x 0) w₂ t.2.1 * row3Term p (x 1) w₃ t.1)
    (fun t => row1Term p (x 2) w₁ t.2.2 * row2Term p (x 1) w₂ t.2.1 * row3Term p (x 0) w₃ t.1)
    (fun t => row1Term p (x 1) w₁ t.2.2 * row2Term p (x 0) w₂ t.2.1 * row3Term p (x 2) w₃ t.1)
    (fun t => row1Term p (x 0) w₁ t.2.2 * row2Term p (x 2) w₂ t.2.1 * row3Term p (x 1) w₃ t.1)

noncomputable def rowWordSelectedTrace (p : ℕ) [Fact p.Prime]
    (x y z : GaloisField p 3) (w₁ : Row1Word) (w₂ : Row2Word)
    (w₃ : Row3Word) : ZMod p :=
  if D6₁[w₁.i₀].height + D6₂[w₂.i₀].height + D6₃[w₃.i₀].height = 5 ∧
      D6₁[w₁.i₁].height + D6₂[w₂.i₁].height + D6₃[w₃.i₁].height = 5 ∧
      T6₁[w₁.i₂].height + T6₂[w₂.i₂].height + T6₃[w₃.i₂].height = 6 then
    (D6₁[w₁.i₀].sign * D6₁[w₁.i₁].sign * T6₁[w₁.i₂].sign : ZMod p) *
    (D6₂[w₂.i₀].sign * D6₂[w₂.i₁].sign * T6₂[w₂.i₂].sign : ZMod p) *
    (D6₃[w₃.i₀].sign * D6₃[w₃.i₁].sign * T6₃[w₃.i₂].sign : ZMod p) *
    Algebra.trace (ZMod p) (GaloisField p 3)
      ((x ^ row1DigitPowerExponent p w₁) *
       (y ^ row2DigitPowerExponent p w₂) *
       (z ^ row3DigitPowerExponent p w₃))
  else 0

theorem row_words_digit_monomial_factorization (p : ℕ) [Fact p.Prime]
    (x y z : GaloisField p 3) (d₀ d₁ : D6OptionTriple)
    (d₂ : T6OptionTriple) :
    let w := rowWordsDigitOptionsEquiv.symm (d₀, d₁, d₂)
    (x ^ row1DigitPowerExponent p w.2.2) *
      (y ^ row2DigitPowerExponent p w.2.1) *
      (z ^ row3DigitPowerExponent p w.1) =
      ((x ^ D6₁[d₀.1].value) * (y ^ D6₂[d₀.2.1].value) *
        (z ^ D6₃[d₀.2.2].value)) *
      (((x ^ (p : ℕ)) ^ D6₁[d₁.1].value) *
        ((y ^ (p : ℕ)) ^ D6₂[d₁.2.1].value) *
        ((z ^ (p : ℕ)) ^ D6₃[d₁.2.2].value)) *
      (((x ^ ((p : ℕ) ^ 2)) ^ T6₁[d₂.1].value) *
        ((y ^ ((p : ℕ) ^ 2)) ^ T6₂[d₂.2.1].value) *
        ((z ^ ((p : ℕ) ^ 2)) ^ T6₃[d₂.2.2].value)) := by
  dsimp only [rowWordsDigitOptionsEquiv]
  simp [row1DigitPowerExponent, row2DigitPowerExponent, row3DigitPowerExponent,
    pow_add, pow_mul, pow_two]
  ring

theorem row_words_weighted_monomial_factorization (p : ℕ) [Fact p.Prime]
    (x y z : GaloisField p 3) (d₀ d₁ : D6OptionTriple)
    (d₂ : T6OptionTriple) :
    let w := rowWordsDigitOptionsEquiv.symm (d₀, d₁, d₂)
    (x ^ row1DigitPowerExponent p w.2.2) *
      (y ^ row2DigitPowerExponent p w.2.1) *
      (z ^ row3DigitPowerExponent p w.1) *
      algebraMap (ZMod p) (GaloisField p 3)
        ((D6_option_weight d₀ : ZMod p) * (D6_option_weight d₁ : ZMod p) *
          (T6_option_weight d₂ : ZMod p)) =
    (D6_option_weight d₀ : GaloisField p 3) *
      (D6_option_weight d₁ : GaloisField p 3) *
      (T6_option_weight d₂ : GaloisField p 3) *
      (x ^ (Nat.card (ZMod p) ^ (0 : ℕ))) ^ (D6_option_label d₀).1.val *
      (y ^ (Nat.card (ZMod p) ^ (0 : ℕ))) ^ (D6_option_label d₀).2.1.val *
      (z ^ (Nat.card (ZMod p) ^ (0 : ℕ))) ^ (D6_option_label d₀).2.2.val *
      (x ^ (Nat.card (ZMod p) ^ (1 : ℕ))) ^ (D6_option_label d₁).1.val *
      (y ^ (Nat.card (ZMod p) ^ (1 : ℕ))) ^ (D6_option_label d₁).2.1.val *
      (z ^ (Nat.card (ZMod p) ^ (1 : ℕ))) ^ (D6_option_label d₁).2.2.val *
      (x ^ (Nat.card (ZMod p) ^ (2 : ℕ))) ^ (T6_option_label d₂).1.val *
      (y ^ (Nat.card (ZMod p) ^ (2 : ℕ))) ^ (T6_option_label d₂).2.1.val *
      (z ^ (Nat.card (ZMod p) ^ (2 : ℕ))) ^ (T6_option_label d₂).2.2.val := by
  classical
  dsimp only
  rw [row_words_digit_monomial_factorization]
  simp only [map_mul, map_intCast, D6_option_label, T6_option_label,
    D6₁_label_val, D6₂_label_val, D6₃_label_val,
    T6₁_label_val, T6₂_label_val, T6₃_label_val, Nat.card_zmod]
  norm_cast
  ring

theorem digit_option_sum_factorization {R : Type*} [CommRing R]
    (X Y Z : Fin 3 → R) :
    (∑ d₀ : D6OptionTriple, ∑ d₁ : D6OptionTriple, ∑ d₂ : T6OptionTriple,
      (D6_option_weight d₀ : R) * (D6_option_weight d₁ : R) *
        (T6_option_weight d₂ : R) *
        (X 0) ^ (D6_option_label d₀).1.val *
        (Y 0) ^ (D6_option_label d₀).2.1.val *
        (Z 0) ^ (D6_option_label d₀).2.2.val *
        (X 1) ^ (D6_option_label d₁).1.val *
        (Y 1) ^ (D6_option_label d₁).2.1.val *
        (Z 1) ^ (D6_option_label d₁).2.2.val *
        (X 2) ^ (T6_option_label d₂).1.val *
        (Y 2) ^ (T6_option_label d₂).2.1.val *
        (Z 2) ^ (T6_option_label d₂).2.2.val) =
      (∑ d₀ : D6OptionTriple,
        (D6_option_weight d₀ : R) *
          (X 0) ^ (D6_option_label d₀).1.val *
          (Y 0) ^ (D6_option_label d₀).2.1.val *
          (Z 0) ^ (D6_option_label d₀).2.2.val) *
      (∑ d₁ : D6OptionTriple,
        (D6_option_weight d₁ : R) *
          (X 1) ^ (D6_option_label d₁).1.val *
          (Y 1) ^ (D6_option_label d₁).2.1.val *
          (Z 1) ^ (D6_option_label d₁).2.2.val) *
      (∑ d₂ : T6OptionTriple,
        (T6_option_weight d₂ : R) *
          (X 2) ^ (T6_option_label d₂).1.val *
          (Y 2) ^ (T6_option_label d₂).2.1.val *
          (Z 2) ^ (T6_option_label d₂).2.2.val) := by
  classical
  let f₀ : D6OptionTriple → R := fun d =>
    (D6_option_weight d : R) * (X 0) ^ (D6_option_label d).1.val *
      (Y 0) ^ (D6_option_label d).2.1.val * (Z 0) ^ (D6_option_label d).2.2.val
  let f₁ : D6OptionTriple → R := fun d =>
    (D6_option_weight d : R) * (X 1) ^ (D6_option_label d).1.val *
      (Y 1) ^ (D6_option_label d).2.1.val * (Z 1) ^ (D6_option_label d).2.2.val
  let f₂ : T6OptionTriple → R := fun d =>
    (T6_option_weight d : R) * (X 2) ^ (T6_option_label d).1.val *
      (Y 2) ^ (T6_option_label d).2.1.val * (Z 2) ^ (T6_option_label d).2.2.val
  calc
    _ = ∑ d₀ : D6OptionTriple, ∑ d₁ : D6OptionTriple, ∑ d₂ : T6OptionTriple,
        f₀ d₀ * f₁ d₁ * f₂ d₂ := by
          apply Finset.sum_congr rfl
          intro d₀ h₀
          apply Finset.sum_congr rfl
          intro d₁ h₁
          apply Finset.sum_congr rfl
          intro d₂ h₂
          simp only [f₀, f₁, f₂]
          ring
    _ = (∑ d₀, f₀ d₀) * (∑ d₁, f₁ d₁) * (∑ d₂, f₂ d₂) :=
      sum_three_factors f₀ f₁ f₂
    _ = _ := by simp only [f₀, f₁, f₂]

theorem digit_option_sum_eq_vandermonde_product {R : Type*} [CommRing R]
    (X Y Z : Fin 3 → R) :
    (∑ d₀ : D6OptionTriple, ∑ d₁ : D6OptionTriple, ∑ d₂ : T6OptionTriple,
      (D6_option_weight d₀ : R) * (D6_option_weight d₁ : R) *
        (T6_option_weight d₂ : R) *
        (X 0) ^ (D6_option_label d₀).1.val *
        (Y 0) ^ (D6_option_label d₀).2.1.val *
        (Z 0) ^ (D6_option_label d₀).2.2.val *
        (X 1) ^ (D6_option_label d₁).1.val *
        (Y 1) ^ (D6_option_label d₁).2.1.val *
        (Z 1) ^ (D6_option_label d₁).2.2.val *
        (X 2) ^ (T6_option_label d₂).1.val *
        (Y 2) ^ (T6_option_label d₂).2.1.val *
        (Z 2) ^ (T6_option_label d₂).2.2.val) =
      vandermondeEval (X 0) (Y 0) (Z 0) *
        vandermondeEval (X 1) (Y 1) (Z 1) *
        vandermondeEval (X 2) (Y 2) (Z 2) := by
  rw [digit_option_sum_factorization]
  exact source_three_digit_option_polynomial_product X Y Z

theorem row_word_selected_trace_as_weighted_trace (p : ℕ) [Fact p.Prime]
    (x y z : GaloisField p 3) (w₁ : Row1Word) (w₂ : Row2Word)
    (w₃ : Row3Word) :
    rowWordSelectedTrace p x y z w₁ w₂ w₃ =
      Algebra.trace (ZMod p) (GaloisField p 3)
        ((x ^ row1DigitPowerExponent p w₁) *
          (y ^ row2DigitPowerExponent p w₂) *
          (z ^ row3DigitPowerExponent p w₃) *
          algebraMap (ZMod p) (GaloisField p 3)
            ((D6_option_weight (w₁.i₀, w₂.i₀, w₃.i₀) : ZMod p) *
              (D6_option_weight (w₁.i₁, w₂.i₁, w₃.i₁) : ZMod p) *
              (T6_option_weight (w₁.i₂, w₂.i₂, w₃.i₂) : ZMod p))) := by
  rw [Heilbronn.Encoding.trace_mul_algebraMap]
  unfold rowWordSelectedTrace
  rw [← row_word_signed_height_factorization]
  by_cases h : D6₁[w₁.i₀].height + D6₂[w₂.i₀].height + D6₃[w₃.i₀].height = 5 ∧
      D6₁[w₁.i₁].height + D6₂[w₂.i₁].height + D6₃[w₃.i₁].height = 5 ∧
      T6₁[w₁.i₂].height + T6₂[w₂.i₂].height + T6₃[w₃.i₂].height = 6
  · simp
  · simp

theorem all_words_selected_trace_as_digit_sum (p : ℕ) [Fact p.Prime]
    (x y z : GaloisField p 3) :
    (∑ w₃ : Row3Word, ∑ w₂ : Row2Word, ∑ w₁ : Row1Word,
      rowWordSelectedTrace p x y z w₁ w₂ w₃) =
      Algebra.trace (ZMod p) (GaloisField p 3)
        (∑ d₀ : D6OptionTriple, ∑ d₁ : D6OptionTriple, ∑ d₂ : T6OptionTriple,
          let w := rowWordsDigitOptionsEquiv.symm (d₀, d₁, d₂)
          (x ^ row1DigitPowerExponent p w.2.2) *
            (y ^ row2DigitPowerExponent p w.2.1) *
            (z ^ row3DigitPowerExponent p w.1) *
            algebraMap (ZMod p) (GaloisField p 3)
              ((D6_option_weight d₀ : ZMod p) * (D6_option_weight d₁ : ZMod p) *
                (T6_option_weight d₂ : ZMod p))) := by
  rw [sum_row_words_eq_sum_digit_options
    (fun w₃ w₂ w₁ => rowWordSelectedTrace p x y z w₁ w₂ w₃)]
  simp_rw [row_word_selected_trace_as_weighted_trace]
  simp only [map_sum]
  simp [rowWordsDigitOptionsEquiv]

set_option maxHeartbeats 1000000 in
theorem all_words_selected_trace_as_polynomial_sum (p : ℕ) [Fact p.Prime]
    (x y z : GaloisField p 3) :
    let X : Fin 3 → GaloisField p 3 :=
      fun t => x ^ (Nat.card (ZMod p) ^ (t : ℕ))
    let Y : Fin 3 → GaloisField p 3 :=
      fun t => y ^ (Nat.card (ZMod p) ^ (t : ℕ))
    let Z : Fin 3 → GaloisField p 3 :=
      fun t => z ^ (Nat.card (ZMod p) ^ (t : ℕ))
    (∑ w₃ : Row3Word, ∑ w₂ : Row2Word, ∑ w₁ : Row1Word,
      rowWordSelectedTrace p x y z w₁ w₂ w₃) =
      Algebra.trace (ZMod p) (GaloisField p 3)
        (∑ d₀ : D6OptionTriple, ∑ d₁ : D6OptionTriple, ∑ d₂ : T6OptionTriple,
          (D6_option_weight d₀ : GaloisField p 3) *
            (D6_option_weight d₁ : GaloisField p 3) *
            (T6_option_weight d₂ : GaloisField p 3) *
            (X 0) ^ (D6_option_label d₀).1.val *
            (Y 0) ^ (D6_option_label d₀).2.1.val *
            (Z 0) ^ (D6_option_label d₀).2.2.val *
            (X 1) ^ (D6_option_label d₁).1.val *
            (Y 1) ^ (D6_option_label d₁).2.1.val *
            (Z 1) ^ (D6_option_label d₁).2.2.val *
            (X 2) ^ (T6_option_label d₂).1.val *
            (Y 2) ^ (T6_option_label d₂).2.1.val *
            (Z 2) ^ (T6_option_label d₂).2.2.val) := by
  classical
  rw [all_words_selected_trace_as_digit_sum]
  apply congrArg (Algebra.trace (ZMod p) (GaloisField p 3))
  apply Finset.sum_congr rfl
  intro d₀ h₀
  apply Finset.sum_congr rfl
  intro d₁ h₁
  apply Finset.sum_congr rfl
  intro d₂ h₂
  simpa using row_words_weighted_monomial_factorization p x y z d₀ d₁ d₂

theorem all_words_selected_trace_eq_three_norm (p : ℕ) [Fact p.Prime]
    (x y z : GaloisField p 3) :
    (∑ w₃ : Row3Word, ∑ w₂ : Row2Word, ∑ w₁ : Row1Word,
      rowWordSelectedTrace p x y z w₁ w₂ w₃) =
      (3 : ZMod p) * Algebra.norm (ZMod p) ((y - x) * (z - x) * (z - y)) := by
  let X : Fin 3 → GaloisField p 3 := fun t => x ^ (Nat.card (ZMod p) ^ (t : ℕ))
  let Y : Fin 3 → GaloisField p 3 := fun t => y ^ (Nat.card (ZMod p) ^ (t : ℕ))
  let Z : Fin 3 → GaloisField p 3 := fun t => z ^ (Nat.card (ZMod p) ^ (t : ℕ))
  calc
    _ = Algebra.trace (ZMod p) (GaloisField p 3)
        (vandermondeEval (X 0) (Y 0) (Z 0) *
          vandermondeEval (X 1) (Y 1) (Z 1) *
          vandermondeEval (X 2) (Y 2) (Z 2)) := by
          rw [all_words_selected_trace_as_polynomial_sum]
          congr 1
          exact digit_option_sum_eq_vandermonde_product X Y Z
    _ = Algebra.trace (ZMod p) (GaloisField p 3)
        (algebraMap (ZMod p) (GaloisField p 3)
          (Algebra.norm (ZMod p) ((y - x) * (z - x) * (z - y)))) := by
          congr 1
          simpa [X, Y, Z] using
            (Heilbronn.Encoding.norm_vandermonde_eval_product
              (Heilbronn.Encoding.galoisField3_parameters p).1 x y z).symm
    _ = (3 : ZMod p) * Algebra.norm (ZMod p) ((y - x) * (z - x) * (z - y)) := by
          rw [Heilbronn.Encoding.trace_base_scalar,
            (Heilbronn.Encoding.galoisField3_parameters p).1]
          simp

theorem all_words_selected_trace_digit_reindex (p : ℕ) [Fact p.Prime]
    (x y z : GaloisField p 3) :
    (∑ w₃ : Row3Word, ∑ w₂ : Row2Word, ∑ w₁ : Row1Word,
      rowWordSelectedTrace p x y z w₁ w₂ w₃) =
      ∑ d₀ : D6OptionTriple, ∑ d₁ : D6OptionTriple, ∑ d₂ : T6OptionTriple,
        rowWordSelectedTrace p x y z
          (rowWordsDigitOptionsEquiv.symm (d₀, d₁, d₂)).2.2
          (rowWordsDigitOptionsEquiv.symm (d₀, d₁, d₂)).2.1
          (rowWordsDigitOptionsEquiv.symm (d₀, d₁, d₂)).1 := by
  exact sum_row_words_eq_sum_digit_options
    (fun w₃ w₂ w₁ => rowWordSelectedTrace p x y z w₁ w₂ w₃)

theorem row_word_selected_det_trace_convolution (p : ℕ) [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (w₁ : Row1Word) (w₂ : Row2Word)
    (w₃ : Row3Word) :
    (∑ s : Fin 5, ∑ ν : Fin 3, ∑ μ : Fin 3,
      if row1Position w₁ μ + row2Position w₂ ν + row3Position w₃ s = 1259 then
        (Matrix.of (fun i j : Fin 3 =>
          if i = 0 then row1Term p (x j) w₁ μ else
          if i = 1 then row2Term p (x j) w₂ ν else row3Term p (x j) w₃ s)).det
      else 0) =
      rowWordSelectedTrace p (x 0) (x 1) (x 2) w₁ w₂ w₃ +
      rowWordSelectedTrace p (x 1) (x 2) (x 0) w₁ w₂ w₃ +
      rowWordSelectedTrace p (x 2) (x 0) (x 1) w₁ w₂ w₃ -
      rowWordSelectedTrace p (x 2) (x 1) (x 0) w₁ w₂ w₃ -
      rowWordSelectedTrace p (x 1) (x 0) (x 2) w₁ w₂ w₃ -
      rowWordSelectedTrace p (x 0) (x 2) (x 1) w₁ w₂ w₃ := by
  rw [row_word_selected_det_trace_alternation]
  simp only [rowWordSelectedProductConvolution]
  simp_rw [row_word_selected_trace_convolution]
  simp only [rowWordSelectedTrace]

theorem all_words_selected_det_trace_convolution (p : ℕ) [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) :
    (∑ w₃ : Row3Word, ∑ w₂ : Row2Word, ∑ w₁ : Row1Word,
      ∑ s : Fin 5, ∑ ν : Fin 3, ∑ μ : Fin 3,
        if row1Position w₁ μ + row2Position w₂ ν + row3Position w₃ s = 1259 then
          (Matrix.of (fun i j : Fin 3 =>
            if i = 0 then row1Term p (x j) w₁ μ else
            if i = 1 then row2Term p (x j) w₂ ν else row3Term p (x j) w₃ s)).det
        else 0) =
      (∑ w₃ : Row3Word, ∑ w₂ : Row2Word, ∑ w₁ : Row1Word,
        rowWordSelectedTrace p (x 0) (x 1) (x 2) w₁ w₂ w₃) +
      (∑ w₃ : Row3Word, ∑ w₂ : Row2Word, ∑ w₁ : Row1Word,
        rowWordSelectedTrace p (x 1) (x 2) (x 0) w₁ w₂ w₃) +
      (∑ w₃ : Row3Word, ∑ w₂ : Row2Word, ∑ w₁ : Row1Word,
        rowWordSelectedTrace p (x 2) (x 0) (x 1) w₁ w₂ w₃) -
      (∑ w₃ : Row3Word, ∑ w₂ : Row2Word, ∑ w₁ : Row1Word,
        rowWordSelectedTrace p (x 2) (x 1) (x 0) w₁ w₂ w₃) -
      (∑ w₃ : Row3Word, ∑ w₂ : Row2Word, ∑ w₁ : Row1Word,
        rowWordSelectedTrace p (x 1) (x 0) (x 2) w₁ w₂ w₃) -
      (∑ w₃ : Row3Word, ∑ w₂ : Row2Word, ∑ w₁ : Row1Word,
        rowWordSelectedTrace p (x 0) (x 2) (x 1) w₁ w₂ w₃) := by
  classical
  simp_rw [row_word_selected_det_trace_convolution]
  simp_rw [← Fintype.sum_prod_type']
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem all_words_selected_det_coeff_eq_18_norm (p : ℕ) [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) :
    (∑ w₃ : Row3Word, ∑ w₂ : Row2Word, ∑ w₁ : Row1Word,
      ∑ s : Fin 5, ∑ ν : Fin 3, ∑ μ : Fin 3,
        if row1Position w₁ μ + row2Position w₂ ν + row3Position w₃ s = 1259 then
          (Matrix.of (fun i j : Fin 3 =>
            if i = 0 then row1Term p (x j) w₁ μ else
            if i = 1 then row2Term p (x j) w₂ ν else row3Term p (x j) w₃ s)).det
        else 0) =
      (18 : ZMod p) * Algebra.norm (ZMod p)
        ((x 1 - x 0) * (x 2 - x 0) * (x 2 - x 1)) := by
  rw [all_words_selected_det_trace_convolution]
  rw [all_words_selected_trace_eq_three_norm p (x 0) (x 1) (x 2),
    all_words_selected_trace_eq_three_norm p (x 1) (x 2) (x 0),
    all_words_selected_trace_eq_three_norm p (x 2) (x 0) (x 1),
    all_words_selected_trace_eq_three_norm p (x 2) (x 1) (x 0),
    all_words_selected_trace_eq_three_norm p (x 1) (x 0) (x 2),
    all_words_selected_trace_eq_three_norm p (x 0) (x 2) (x 1)]
  let N := fun a b c : GaloisField p 3 =>
    Algebra.norm (ZMod p) ((b - a) * (c - a) * (c - b))
  have hodd : Odd (Module.finrank (ZMod p) (GaloisField p 3)) := by
    rw [(Heilbronn.Encoding.galoisField3_parameters p).1]
    decide
  have hnorm := Heilbronn.Encoding.norm_vandermonde_six_sum hodd
    (x 0) (x 1) (x 2)
  change N (x 0) (x 1) (x 2) - N (x 0) (x 2) (x 1) +
    N (x 1) (x 2) (x 0) - N (x 1) (x 0) (x 2) +
    N (x 2) (x 0) (x 1) - N (x 2) (x 1) (x 0) =
      6 • N (x 0) (x 1) (x 2) at hnorm
  calc
    _ = (3 : ZMod p) *
        (N (x 0) (x 1) (x 2) - N (x 0) (x 2) (x 1) +
          N (x 1) (x 2) (x 0) - N (x 1) (x 0) (x 2) +
          N (x 2) (x 0) (x 1) - N (x 2) (x 1) (x 0)) := by ring
    _ = (3 : ZMod p) * (6 • N (x 0) (x 1) (x 2)) := by rw [hnorm]
    _ = (18 : ZMod p) * N (x 0) (x 1) (x 2) := by
      simp [Algebra.smul_def]
      ring

theorem all_words_selected_det_coeff_ne_zero (p : ℕ) [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (h18 : (18 : ZMod p) ≠ 0)
    (h01 : x 0 ≠ x 1) (h02 : x 0 ≠ x 2) (h12 : x 1 ≠ x 2) :
    (∑ w₃ : Row3Word, ∑ w₂ : Row2Word, ∑ w₁ : Row1Word,
      ∑ s : Fin 5, ∑ ν : Fin 3, ∑ μ : Fin 3,
        if row1Position w₁ μ + row2Position w₂ ν + row3Position w₃ s = 1259 then
          (Matrix.of (fun i j : Fin 3 =>
            if i = 0 then row1Term p (x j) w₁ μ else
            if i = 1 then row2Term p (x j) w₂ ν else row3Term p (x j) w₃ s)).det
        else 0) ≠ 0 := by
  rw [all_words_selected_det_coeff_eq_18_norm]
  exact mul_ne_zero h18 (Heilbronn.Encoding.norm_vandermonde_nonzero
    (x 0) (x 1) (x 2) h01 h02 h12)

theorem row1_row3_control_target_impossible (w₁ : Row1Word) (μ : Fin 3)
    (w₃ : Row3Word) (s : Fin 5) :
    row1Position w₁ μ + row3Position w₃ s ≠ 1259 := by
  have hnot := control_not_selected μ.val (4 - s.val) (by omega) (by omega)
    w₁.i₀ w₁.i₁ w₃.i₀ w₃.i₁ w₁.i₂ w₃.i₂
  intro h
  apply hnot
  dsimp [row1Position, row3Position] at h ⊢
  omega


noncomputable def row1ResiduePolynomial (p : ℕ) [Fact p.Prime]
    (x : GaloisField p 3) : Polynomial (ZMod p) :=
  ∑ z : Row1Word × Fin 3,
    Polynomial.monomial (row1Position z.1 z.2) (row1Term p x z.1 z.2)

noncomputable def row2ResiduePolynomial (p : ℕ) [Fact p.Prime]
    (x : GaloisField p 3) : Polynomial (ZMod p) :=
  (∑ z : Row2Word × Fin 3,
    Polynomial.monomial (row2Position z.1 z.2) (row2Term p x z.1 z.2)) +
    Polynomial.C (((galoisField3Basis p).repr x 0 *
      (Algebra.norm (ZMod p) x) ^ 2 : ZMod p))

noncomputable def row3ResiduePolynomial (p : ℕ) [Fact p.Prime]
    (x : GaloisField p 3) : Polynomial (ZMod p) :=
  ∑ z : Row3Word × Fin 5,
    Polynomial.monomial (row3Position z.1 z.2) (row3Term p x z.1 z.2)

abbrev Row1TermIndex := Row1Word × Fin 3
abbrev Row2TermIndex := (Row2Word × Fin 3) ⊕ Unit
abbrev Row3TermIndex := Row3Word × Fin 5

def row2OptionPosition : Row2TermIndex → ℕ
  | .inl z => row2Position z.1 z.2
  | .inr _ => 0

noncomputable def row2OptionTerm (p : ℕ) [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) : Row2TermIndex → Fin 3 → ZMod p
  | .inl z, j => row2Term p (x j) z.1 z.2
  | .inr _, j => (galoisField3Basis p).repr (x j) 0 *
      (Algebra.norm (ZMod p) (x j)) ^ 2

noncomputable def sourcePositionPolynomialMatrix (p : ℕ) [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) : Matrix (Fin 3) (Fin 3) (Polynomial (ZMod p)) :=
  Matrix.of (fun i j =>
    if i = 0 then ∑ a : Row1TermIndex,
      Polynomial.monomial (row1Position a.1 a.2) (row1Term p (x j) a.1 a.2) else
    if i = 1 then ∑ b : Row2TermIndex,
      Polynomial.monomial (row2OptionPosition b) (row2OptionTerm p x b j) else
    ∑ c : Row3TermIndex,
      Polynomial.monomial (row3Position c.1 c.2) (row3Term p (x j) c.1 c.2))

set_option maxRecDepth 10000 in
/-- Every entry in the source matrix has degree below the 1260-position window;
this is the degree side condition needed to lift its coefficients to integer
digit polynomials. -/
theorem sourcePositionPolynomialMatrix_natDegree_lt (p : ℕ) [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) :
    ∀ i j, (sourcePositionPolynomialMatrix p x i j).natDegree < 1260 := by
  classical
  intro i j
  fin_cases i
  · simp only [sourcePositionPolynomialMatrix, Matrix.of_apply]
    apply lt_of_le_of_lt
      (Polynomial.natDegree_sum_le_of_forall_le (s := Finset.univ) (n := 1259)
        (fun a : Row1TermIndex =>
          Polynomial.monomial (row1Position a.1 a.2) (row1Term p (x j) a.1 a.2)) ?_)
      (by omega)
    intro a ha
    exact (Polynomial.natDegree_monomial_le
      (row1Term p (x j) a.1 a.2)).trans (by
        have h := row1_position_bound_actual a.1 a.2
        omega)
  · simp only [sourcePositionPolynomialMatrix, Matrix.of_apply]
    apply lt_of_le_of_lt
      (Polynomial.natDegree_sum_le_of_forall_le (s := Finset.univ) (n := 1259)
        (fun b : Row2TermIndex =>
          Polynomial.monomial (row2OptionPosition b) (row2OptionTerm p x b j)) ?_)
      (by omega)
    intro b hb
    cases b with
    | inl z =>
        exact (Polynomial.natDegree_monomial_le
          (row2OptionTerm p x (Sum.inl z) j)).trans
          (Nat.le_of_lt (by
            simp [row2OptionPosition]
            have h := row2_position_bound_actual z.1 z.2
            omega))
    | inr u =>
        simp [row2OptionPosition]
  · simp only [sourcePositionPolynomialMatrix, Matrix.of_apply]
    apply lt_of_le_of_lt
      (Polynomial.natDegree_sum_le_of_forall_le (s := Finset.univ) (n := 1259)
        (fun c : Row3TermIndex =>
          Polynomial.monomial (row3Position c.1 c.2) (row3Term p (x j) c.1 c.2)) ?_)
      (by omega)
    intro c hc
    exact (Polynomial.natDegree_monomial_le
      (row3Term p (x j) c.1 c.2)).trans
      (by
        have h := row3_position_bound_actual c.1 c.2
        omega)

set_option maxRecDepth 10000 in
theorem row2_control_option_not_selected (a : Row1TermIndex) (c : Row3TermIndex) :
    row1Position a.1 a.2 + row2OptionPosition (.inr ()) +
      row3Position c.1 c.2 ≠ 1259 := by
  rcases a with ⟨w₁, μ⟩
  rcases c with ⟨w₃, s⟩
  simpa [row2OptionPosition] using
    row1_row3_control_target_impossible w₁ μ w₃ s

set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
theorem source_position_selected_sum_excludes_control (p : ℕ) [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) :
    (∑ c : Row3TermIndex, ∑ b : Row2TermIndex, ∑ a : Row1TermIndex,
      if row1Position a.1 a.2 + row2OptionPosition b + row3Position c.1 c.2 = 1259 then
        (Matrix.of (fun i j : Fin 3 =>
          if i = 0 then row1Term p (x j) a.1 a.2 else
          if i = 1 then row2OptionTerm p x b j else row3Term p (x j) c.1 c.2)).det
      else 0) =
    (∑ c : Row3TermIndex, ∑ b : Row2Word × Fin 3, ∑ a : Row1TermIndex,
      if row1Position a.1 a.2 + row2Position b.1 b.2 + row3Position c.1 c.2 = 1259 then
        (Matrix.of (fun i j : Fin 3 =>
          if i = 0 then row1Term p (x j) a.1 a.2 else
          if i = 1 then row2Term p (x j) b.1 b.2 else row3Term p (x j) c.1 c.2)).det
      else 0) := by
  classical
  have hc : ∀ a : Row1TermIndex, ∀ c : Row3TermIndex,
      row1Position a.1 a.2 + row3Position c.1 c.2 ≠ 1259 := by
    intro a c
    simpa [row2OptionPosition] using row2_control_option_not_selected a c
  simp [Fintype.sum_sum_type, row2OptionPosition, row2OptionTerm, hc]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem source_position_polynomial_det_coeff (p : ℕ) [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (u : ℕ) :
    (sourcePositionPolynomialMatrix p x).det.coeff u =
      ∑ c : Row3TermIndex, ∑ b : Row2TermIndex, ∑ a : Row1TermIndex,
        if row1Position a.1 a.2 + row2OptionPosition b + row3Position c.1 c.2 = u then
          (Matrix.of (fun i j : Fin 3 =>
            if i = 0 then row1Term p (x j) a.1 a.2 else
            if i = 1 then row2OptionTerm p x b j else row3Term p (x j) c.1 c.2)).det
        else 0 := by
  classical
  simpa [sourcePositionPolynomialMatrix] using
    (Heilbronn.CompositeWindow.coeff_det_three_row_monomial_sums
      (R := ZMod p) (s₀ := Finset.univ) (s₁ := Finset.univ) (s₂ := Finset.univ)
      (p₀ := fun a : Row1Word × Fin 3 => row1Position a.1 a.2)
      (p₁ := row2OptionPosition)
      (p₂ := fun c : Row3Word × Fin 5 => row3Position c.1 c.2)
      (d₀ := fun a j => row1Term p (x j) a.1 a.2)
      (d₁ := row2OptionTerm p x)
      (d₂ := fun c j => row3Term p (x j) c.1 c.2) u)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem source_position_det_coeff_eq_18_norm (p : ℕ) [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) :
    (sourcePositionPolynomialMatrix p x).det.coeff 1259 =
      (18 : ZMod p) * Algebra.norm (ZMod p)
        ((x 1 - x 0) * (x 2 - x 0) * (x 2 - x 1)) := by
  rw [source_position_polynomial_det_coeff, source_position_selected_sum_excludes_control]
  let α := Row3TermIndex × ((Row2Word × Fin 3) × Row1TermIndex)
  let β := Row3Word × (Row2Word × (Row1Word × (Fin 5 × (Fin 3 × Fin 3))))
  let e : α ≃ β := {
    toFun := fun i => (i.1.1, (i.2.1.1, (i.2.2.1, (i.1.2, (i.2.1.2, i.2.2.2)))))
    invFun := fun i => ((i.1, i.2.2.2.1), ((i.2.1, i.2.2.2.2.1),
      (i.2.2.1, i.2.2.2.2.2)))
    left_inv := by
      intro i
      rcases i with ⟨⟨w₃, s⟩, ⟨⟨w₂, ν⟩, ⟨w₁, μ⟩⟩⟩
      rfl
    right_inv := by
      intro i
      rcases i with ⟨w₃, ⟨w₂, ⟨w₁, ⟨s, ⟨ν, μ⟩⟩⟩⟩⟩
      rfl }
  let fs : α → ZMod p := fun i =>
    if row1Position i.2.2.1 i.2.2.2 + row2Position i.2.1.1 i.2.1.2 +
        row3Position i.1.1 i.1.2 = 1259 then
      (Matrix.of (fun j k : Fin 3 =>
        if j = 0 then row1Term p (x k) i.2.2.1 i.2.2.2 else
        if j = 1 then row2Term p (x k) i.2.1.1 i.2.1.2 else
          row3Term p (x k) i.1.1 i.1.2)).det
    else 0
  let ft : β → ZMod p := fun i =>
    if row1Position i.2.2.1 i.2.2.2.2.2 +
        row2Position i.2.1 i.2.2.2.2.1 +
        row3Position i.1 i.2.2.2.1 = 1259 then
      (Matrix.of (fun j k : Fin 3 =>
        if j = 0 then row1Term p (x k) i.2.2.1 i.2.2.2.2.2 else
        if j = 1 then row2Term p (x k) i.2.1 i.2.2.2.2.1 else
          row3Term p (x k) i.1 i.2.2.2.1)).det
    else 0
  have hsum : (∑ i : α, fs i) = ∑ i : β, ft i := by
    apply Fintype.sum_equiv e fs ft
    intro i
    rcases i with ⟨⟨w₃, s⟩, ⟨⟨w₂, ν⟩, ⟨w₁, μ⟩⟩⟩
    rfl
  have hsource : (∑ c : Row3TermIndex, ∑ b : Row2Word × Fin 3,
      ∑ a : Row1TermIndex,
        if row1Position a.1 a.2 + row2Position b.1 b.2 + row3Position c.1 c.2 = 1259 then
          (Matrix.of (fun j k : Fin 3 =>
            if j = 0 then row1Term p (x k) a.1 a.2 else
            if j = 1 then row2Term p (x k) b.1 b.2 else row3Term p (x k) c.1 c.2)).det
        else 0) = ∑ i : α, fs i := by
    simp only [← Fintype.sum_prod_type']
    rfl
  have htarget : (∑ w₃ : Row3Word, ∑ w₂ : Row2Word, ∑ w₁ : Row1Word,
      ∑ s : Fin 5, ∑ ν : Fin 3, ∑ μ : Fin 3,
        if row1Position w₁ μ + row2Position w₂ ν + row3Position w₃ s = 1259 then
          (Matrix.of (fun j k : Fin 3 =>
            if j = 0 then row1Term p (x k) w₁ μ else
            if j = 1 then row2Term p (x k) w₂ ν else row3Term p (x k) w₃ s)).det
        else 0) = ∑ i : β, ft i := by
    simp only [← Fintype.sum_prod_type']
    rfl
  rw [hsource, hsum, ← htarget]
  exact all_words_selected_det_coeff_eq_18_norm p x

theorem zmod_eighteen_ne_zero_of_five_le (p : ℕ) [Fact p.Prime]
    (hp : 5 ≤ p) : (18 : ZMod p) ≠ 0 := by
  intro hz
  have hd : p ∣ 18 := (ZMod.natCast_eq_zero_iff 18 p).mp hz
  have hd' : p ∣ 2 * 3 * 3 := by
    simpa only [show 2 * 3 * 3 = (18 : ℕ) by norm_num] using hd
  have hpP : Nat.Prime p := Fact.out
  rcases hpP.dvd_mul.mp hd' with hp6 | hp3
  · rcases hpP.dvd_mul.mp hp6 with hp2 | hp3
    · have hple : p ≤ 2 := Nat.le_of_dvd (by decide) hp2
      omega
    · have hple : p ≤ 3 := Nat.le_of_dvd (by decide) hp3
      omega
  · have hple : p ≤ 3 := Nat.le_of_dvd (by decide) hp3
    omega

theorem source_position_det_coeff_ne_zero (p : ℕ) [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (h18 : (18 : ZMod p) ≠ 0)
    (h01 : x 0 ≠ x 1) (h02 : x 0 ≠ x 2) (h12 : x 1 ≠ x 2) :
    (sourcePositionPolynomialMatrix p x).det.coeff 1259 ≠ 0 := by
  rw [source_position_det_coeff_eq_18_norm]
  exact mul_ne_zero h18 (Heilbronn.Encoding.norm_vandermonde_nonzero
    (x 0) (x 1) (x 2) h01 h02 h12)

theorem source_position_det_coeff_ne_zero_of_five_le (p : ℕ) [Fact p.Prime]
    (hp : 5 ≤ p) (x : Fin 3 → GaloisField p 3)
    (h01 : x 0 ≠ x 1) (h02 : x 0 ≠ x 2) (h12 : x 1 ≠ x 2) :
    (sourcePositionPolynomialMatrix p x).det.coeff 1259 ≠ 0 :=
  source_position_det_coeff_ne_zero p x (zmod_eighteen_ne_zero_of_five_le p hp)
    h01 h02 h12

set_option maxRecDepth 10000 in
theorem row1ResiduePolynomial_coeff (p : ℕ) [Fact p.Prime]
    (x : GaloisField p 3) (v : ℕ) :
    (row1ResiduePolynomial p x).coeff v = row1Residue p x v := by
  classical
  change (Polynomial.lcoeff (ZMod p) v) (∑ z : Row1Word × Fin 3,
    Polynomial.monomial (row1Position z.1 z.2) (row1Term p x z.1 z.2)) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply]
  rw [row1Residue]
  apply Finset.sum_congr rfl
  intro z hz
  simp [Polynomial.coeff_monomial, eq_comm]

set_option maxRecDepth 10000 in
theorem row2ResiduePolynomial_coeff (p : ℕ) [Fact p.Prime]
    (x : GaloisField p 3) (v : ℕ) :
    (row2ResiduePolynomial p x).coeff v = row2Residue p x v := by
  classical
  change (Polynomial.lcoeff (ZMod p) v) ((∑ z : Row2Word × Fin 3,
    Polynomial.monomial (row2Position z.1 z.2) (row2Term p x z.1 z.2)) +
      Polynomial.C (((galoisField3Basis p).repr x 0 *
        (Algebra.norm (ZMod p) x) ^ 2 : ZMod p))) = _
  rw [map_add, map_sum]
  simp only [Polynomial.lcoeff_apply]
  rw [row2Residue, row2OrdinaryResidue]
  congr 1
  · apply Finset.sum_congr rfl
    intro z hz
    simp [Polynomial.coeff_monomial, eq_comm]
  · simp only [Polynomial.coeff_C]

set_option maxRecDepth 10000 in
theorem row3ResiduePolynomial_coeff (p : ℕ) [Fact p.Prime]
    (x : GaloisField p 3) (v : ℕ) :
    (row3ResiduePolynomial p x).coeff v = row3Residue p x v := by
  classical
  change (Polynomial.lcoeff (ZMod p) v) (∑ z : Row3Word × Fin 5,
    Polynomial.monomial (row3Position z.1 z.2) (row3Term p x z.1 z.2)) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply]
  rw [row3Residue]
  apply Finset.sum_congr rfl
  intro z hz
  simp [Polynomial.coeff_monomial, eq_comm]

end Heilbronn.Giraudin

#print axioms Heilbronn.Giraudin.row2_control_option_not_selected
#print axioms Heilbronn.Giraudin.source_position_selected_sum_excludes_control
#print axioms Heilbronn.Giraudin.source_position_polynomial_det_coeff
#print axioms Heilbronn.Giraudin.source_position_det_coeff_eq_18_norm
#print axioms Heilbronn.Giraudin.zmod_eighteen_ne_zero_of_five_le
#print axioms Heilbronn.Giraudin.source_position_det_coeff_ne_zero
#print axioms Heilbronn.Giraudin.source_position_det_coeff_ne_zero_of_five_le
#print axioms Heilbronn.Giraudin.row1ResiduePolynomial_coeff
#print axioms Heilbronn.Giraudin.row2ResiduePolynomial_coeff
#print axioms Heilbronn.Giraudin.row3ResiduePolynomial_coeff
#print axioms Heilbronn.Giraudin.row1_position_bound_actual
#print axioms Heilbronn.Giraudin.row2_position_bound_actual
#print axioms Heilbronn.Giraudin.row3_position_bound_actual
#print axioms Heilbronn.Giraudin.row1_position_in_window
#print axioms Heilbronn.Giraudin.row2_position_in_window
#print axioms Heilbronn.Giraudin.row3_position_in_window
#print axioms Heilbronn.Giraudin.row1_term_at_zero
#print axioms Heilbronn.Giraudin.row2_position_zero_impossible
#print axioms Heilbronn.Giraudin.row3_term_at_zero
#print axioms Heilbronn.Giraudin.row1_zero_residue
#print axioms Heilbronn.Giraudin.row2_zero_residue
#print axioms Heilbronn.Giraudin.row3_zero_residue
#print axioms Heilbronn.Giraudin.source_zero_position_matrix_eq
#print axioms Heilbronn.Giraudin.source_zero_position_det
#print axioms Heilbronn.Giraudin.row1Term_powerBasis_digits
#print axioms Heilbronn.Giraudin.row2Term_powerBasis_digits
#print axioms Heilbronn.Giraudin.row3Term_powerBasis_digits
#print axioms Heilbronn.Giraudin.row1_power_digit_factorization
#print axioms Heilbronn.Giraudin.row2_power_digit_factorization
#print axioms Heilbronn.Giraudin.row3_power_digit_factorization
#print axioms Heilbronn.Giraudin.row_word_trace_convolution
#print axioms Heilbronn.Giraudin.row_word_selected_trace_convolution
#print axioms Heilbronn.Giraudin.all_words_selected_trace_convolution
#print axioms Heilbronn.Giraudin.row_word_selected_det_as_signed_convolution
#print axioms Heilbronn.Giraudin.row_word_selected_det_trace_alternation
#print axioms Heilbronn.Giraudin.row_word_selected_det_trace_convolution
#print axioms Heilbronn.Giraudin.all_words_selected_det_trace_convolution
#print axioms Heilbronn.Giraudin.all_words_selected_trace_eq_three_norm
#print axioms Heilbronn.Giraudin.all_words_selected_det_coeff_eq_18_norm
#print axioms Heilbronn.Giraudin.all_words_selected_det_coeff_ne_zero
#print axioms Heilbronn.Giraudin.row_triple_target_select
#print axioms Heilbronn.Giraudin.row_triple_target_select_iff
#print axioms Heilbronn.Giraudin.row1_row3_control_target_impossible


