-- Prove2me | solution 1 for TargetedClosure.Stability.Vinv_eq
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T05:38:50.783944+00:00
-- url     : https://prove2.me/submissions/61386fe0-dca6-4859-b04e-0e88ce2cba14

import Definitions.hex_bc.hex_a3.Def_TargetedClosure_Stability_Model
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open TargetedClosure.Stability

theorem solution {n : ℕ} (P : Params n) (hP : P.Standing)
    (x : Fin n → ℝ) (hx : IsActivity x) :
    (Vmat P)⁻¹ = Vinv P ∧
    (∀ p q, 0 ≤ (Vmat P)⁻¹ p q) ∧
    (∀ p q, 0 ≤ (Fmat P x * (Vmat P)⁻¹) p q) := by
  obtain ⟨hN, htau, _, hβ, hκ, hγ, hμ, hρ, hρ1, hα, _, _⟩ := hP
  have ha : 0 < P.μ + P.κ := add_pos hμ hκ
  have hb : 0 < P.μ + P.γ := add_pos hμ hγ
  have hρ' : 0 ≤ 1 - P.ρ := sub_nonneg.mpr hρ1
  have collapse (a b c : Fin 3) (i j : Fin n) :
      (∑ k : Fin n, Vmat P (a, i) (c, k) * Vinv P (c, k) (b, j)) =
        if i = j then Vmat P (a, i) (c, i) * Vinv P (c, i) (b, i) else 0 := by
    rw [Finset.sum_eq_single i]
    · split_ifs with h
      · subst j
        rfl
      · simp [Vinv, h]
    · intro k _ hk
      simp [Vmat, Ne.symm hk]
    · simp
  have hmul : Vmat P * Vinv P = 1 := by
    ext ⟨a, i⟩ ⟨b, j⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [collapse]
    by_cases hij : i = j
    · subst j
      fin_cases a <;> fin_cases b <;>
        simp (config := { decide := true }) [Vmat, Vinv, Fin.sum_univ_three] <;>
        field_simp [ha.ne', hb.ne'] <;> ring
    · simp [hij, Prod.mk.injEq]
  have heq : (Vmat P)⁻¹ = Vinv P := Matrix.inv_eq_right_inv hmul
  rw [heq]
  have hi : ∀ p q, 0 ≤ Vinv P p q := by
    intro p q
    unfold Vinv
    split_ifs <;> positivity
  refine ⟨rfl, hi, ?_⟩
  have hmix (k : Fin n) : 0 ≤ mixMass P k := by
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hN i).le (htau i k)
  have hF (p q : Idx n) : 0 ≤ Fmat P x p q := by
    have hs : 0 ≤ ∑ k, P.tau p.2 k * x k * (P.tau q.2 k / mixMass P k) :=
      Finset.sum_nonneg fun k _ =>
        mul_nonneg (mul_nonneg (htau p.2 k) (hx k).1)
          (div_nonneg (htau q.2 k) (hmix k))
    unfold Fmat
    split_ifs
    · exact mul_nonneg (mul_nonneg hβ.le (hN p.2).le) hs
    · exact mul_nonneg (mul_nonneg (mul_nonneg hα hβ.le) (hN p.2).le) hs
    · exact le_rfl
  intro p q
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hF p k) (hi k q)

