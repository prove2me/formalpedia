-- Prove2me | Definitions.hex_fc.hex_e7.Def_ALMC_030
-- name    : ALMC_030
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:23:35.716317+00:00
-- url     : https://prove2.me/theorems/fce754a9-83a1-5116-aa46-f0e9967b10c4
-- title:
--   Almost-linear modular composition library, part 030
-- statement:
--   Part `ALMC_030` of the formal library behind the uniform almost-linear modular-composition circuits (Zhou--Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings, Theorem 1.1): the authors' division-free arithmetic and almost-linear modular-composition Lean developments (ported to this Mathlib), flat platform circuits, postfix circuit programs and their polynomial-time generation, and computable mirrors of the circuit builders. It contains the modules `Solutions.AL.MomentInputs` in dependency order, each wrapped in its own section; it imports `Definitions.Def_ALMC_013`, `Definitions.Def_ALMC_015`.
-- source:
--   Y. Zhou and M. Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings (Theorem 1.1); authors' Lean repositories almost-linear-modular-composition-lean and division-free-arithmetic-lean (Apache-2.0); modules listed in the description

import Definitions.hex_f4.hex_9f.Def_ALMC_013
import Definitions.hex_6f.hex_18.Def_ALMC_015

section
namespace AlmostLinear
open Polynomial DivisionFree DivisionFree.PolynomialArithmetic
variable {P Γ Β : Type} [Fintype P] [Fintype Β]
def momentInputs (L q : ℕ) (selectData : Γ × Fin L → P) :
    Circuit (P ⊕ (Β × Fin q)) ((Γ ⊕ Β) × Fin q) :=
  Circuit.partialWire fun j => match j.1 with
    | .inl γ => if hj : j.2.val < L then
        some (.inl (selectData (γ, ⟨j.2.val, hj⟩))) else none
    | .inr β => some (.inr (β, j.2))
@[simp] theorem momentInputs_cost (L q : ℕ) (selectData : Γ × Fin L → P) :
    (momentInputs L q selectData (Β := Β)).cost = 0 := by simp [momentInputs]
@[simp] theorem momentInputs_constantBits (L q : ℕ) (selectData : Γ × Fin L → P) :
    (momentInputs L q selectData (Β := Β)).constantBits = 0 := by simp [momentInputs]
variable {R : Type*} [CommRing R]
theorem momentInputs_eval_left (L q : ℕ) (selectData : Γ × Fin L → P)
    (d : P → R) (x : Β × Fin q → R) (γ : Γ) (i : Fin q) :
    (momentInputs L q selectData).eval (Sum.elim d x) (.inl γ,i) =
      (resize L q).eval (fun j => d (selectData (γ,j))) i := by
  simp only [momentInputs, Circuit.partialWire_eval, resize_eval]
  split <;> rfl
theorem momentInputs_eval_right (L q : ℕ) (selectData : Γ × Fin L → P)
    (d : P → R) (x : Β × Fin q → R) (β : Β) (i : Fin q) :
    (momentInputs L q selectData).eval (Sum.elim d x) (.inr β,i) = x (β,i) := by
  simp [momentInputs]
noncomputable def fixedMomentPolynomial (L : ℕ) (selectData : Γ × Fin L → P)
    (d : P → R) (γ : Γ) : R[X] :=
  vectorPolynomial L (fun j => d (selectData (γ,j)))
theorem momentInputs_quotient_left (L q : ℕ) (selectData : Γ × Fin L → P)
    (d : P → R) (x : Β × Fin q → R) (γ : Γ) :
    toTruncated (fun i => (momentInputs L q selectData).eval (Sum.elim d x) (.inl γ,i)) =
      AdjoinRoot.mk ((X : R[X]) ^ q) (fixedMomentPolynomial L selectData d γ) := by
  simp only [momentInputs_eval_left]
  change AdjoinRoot.mk ((X : R[X]) ^ q)
    (vectorPolynomial q ((resize L q).eval (fun j => d (selectData (γ,j))))) = _
  rw [vectorPolynomial_resize_mod]
  exact (AdjoinRoot.mk_eq_mk).2 (Polynomial.dvd_modByMonic_sub _ _)
theorem momentInputs_quotient_right (L q : ℕ) (selectData : Γ × Fin L → P)
    (d : P → R) (x : Β × Fin q → R) (β : Β) :
    toTruncated (fun i => (momentInputs L q selectData).eval (Sum.elim d x) (.inr β,i)) =
      toTruncated (fun i => x (β,i)) := by simp only [momentInputs_eval_right]
end AlmostLinear
end


