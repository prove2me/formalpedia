-- Prove2me | solution 1 for ClassNumberFormula.exists_kroneckerSymbol_eq_neg_one_of_fundamental
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-28T11:18:08.997269+00:00
-- url     : https://prove2.me/submissions/aadb77db-eb3f-4948-8eaf-129d38d46692

import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.Data.ZMod.Basic
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Theorems.hex_20.hex_a9.Thm_ClassNumberFormula_kroneckerSymbol_eq_zero_or_one_or_neg_one
import Theorems.hex_e7.hex_78.Thm_ClassNumberFormula_kronecker_dirichlet_ne_one_of_fundamental

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

open ClassNumberFormula

private lemma natAbs_ne_zero_of_abs_gt_two {d : ℤ} (hd : 2 < |d|) : d.natAbs ≠ 0 := by
  intro h
  have : d = 0 := Int.natAbs_eq_zero.mp h
  simp [this] at hd

private lemma chi_eq_one_of_values_zero_or_one
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (h01 : ∀ n : ℕ, χ n = 0 ∨ χ n = 1) : χ = 1 := by
  refine DFunLike.ext _ _ ?_
  intro x
  by_cases hu : IsUnit x
  · -- `χ` on `x` equals `χ` on the natural `x.val`.
    have hx : χ x = χ (x.val : ℕ) := by
      change χ x = χ (x.val : ZMod N)
      simp [ZMod.natCast_zmod_val x]
    have hval : χ (x.val : ℕ) = 0 ∨ χ (x.val : ℕ) = 1 := h01 x.val
    have hne0 : χ x ≠ 0 := by
      intro hz
      exact ((MulChar.apply_eq_zero_iff (χ := χ)).mp hz) hu
    have hχ1 : χ x = 1 := by
      rw [hx] at hne0 ⊢
      exact Or.resolve_left hval hne0
    calc
      χ x = 1 := hχ1
      _ = (1 : DirichletCharacter ℂ N) x := (MulChar.one_apply (R := ZMod N) (R' := ℂ) hu).symm
  · calc
      χ x = 0 := MulChar.map_nonunit χ hu
      _ = (1 : DirichletCharacter ℂ N) x := (MulChar.map_nonunit (1 : DirichletCharacter ℂ N) hu).symm

/-- From nonprincipal + Kronecker values in `{0,±1}`, some `n` has value `-1`. -/
theorem solution (d : ℤ)
    (hd : 2 < |d|) (hfund : IsFundamentalDiscriminant d)
    (χ : DirichletCharacter ℂ d.natAbs)
    (hχ : ∀ n : ℕ, χ n = (kroneckerSymbol d n : ℂ)) :
    ∃ n : ℕ, χ n = -1 := by
  haveI : NeZero d.natAbs := ⟨natAbs_ne_zero_of_abs_gt_two hd⟩
  have hne : χ ≠ 1 :=
    kronecker_dirichlet_ne_one_of_fundamental d hd hfund χ hχ
  have him : ∀ n : ℕ, χ n = 0 ∨ χ n = 1 ∨ χ n = -1 := by
    intro n
    have hv := kroneckerSymbol_eq_zero_or_one_or_neg_one d n
    rw [hχ n]
    rcases hv with h | h | h <;> simp [h]
  by_contra H
  push Not at H
  have h01 : ∀ n : ℕ, χ n = 0 ∨ χ n = 1 := by
    intro n
    rcases him n with h0 | h1 | hm1
    · exact Or.inl h0
    · exact Or.inr h1
    · exact (H n hm1).elim
  exact hne (chi_eq_one_of_values_zero_or_one χ h01)
