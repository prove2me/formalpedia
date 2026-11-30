-- Prove2me | solution 1 for SensitivityBaselineLossNumeric.dual_total_bound
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:59:53.991137+00:00
-- url     : https://prove2.me/submissions/362e793d-01ca-4c94-a5af-f12eaf6f5520

import Definitions.hex_96.hex_bd.Def_Sensitivity214439_Phase0_Solutions_BaselineLossNumeric
import Definitions.hex_ae.hex_e6.Def_Sensitivity214439_Phase0_Solutions_LocalNumericRecurrence
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Range
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SensitivityBaselineLossNumeric
end SensitivityBaselineLossNumeric


/-! Exact soundness of the five-statistic integer dual certificates. -/
open SensitivityBaselineLossNumeric
open scoped BigOperators


theorem _root_.solution {T : Type} (checks : Finset T)
    (r : Recipe) (input output : Array ℕ) (i j : Fin 12) (s : State)
    (branch : Fin 2) (cert : Dual) (hcert : Valid r input output i j s branch cert)
    (height : T → Fin 13) (size : T → Fin 3)
    (hallowed : ∀ t ∈ checks, AllowedColumn r i j s (height t) (size t))
    (hdegree : ∑ t ∈ checks, (size t).val = r.degree)
    (hchecks : checks.card = r.checks)
    (hweak : ∑ t ∈ checks, occupied (r.soft i) (height t).val = s.fi.val)
    (hstrong : ∑ t ∈ checks, occupied (r.soft j) (height t).val = s.fj.val)
    (hextra : extraRequired r j s branch ≤
      ∑ t ∈ checks, occupied (extraCut r j branch) (height t).val) :
    ownFee r input i s + ∑ t ∈ checks, (size t).val * guardFee r input i s (height t).val ≤
      SensitivityLocalNumeric.entry output 2 i.val j.val  := by
  obtain ⟨hd, hex, hcol, hmain⟩ := hcert
  have hsum := Finset.sum_le_sum (s := checks) (fun t ht => (hcol _ _ (hallowed t ht)).2)
  have e1 : ∑ t ∈ checks, (cert.denominator : ℤ) * ((size t).val : ℤ) * (guardFee r input i s (height t).val : ℤ)
      = (cert.denominator : ℤ) * ((∑ t ∈ checks, (size t).val * guardFee r input i s (height t).val : ℕ) : ℤ) := by
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have e2 : ∑ t ∈ checks, (cert.sockets * ((size t).val : ℤ) + cert.checks
        + cert.weak * (occupied (r.soft i) (height t).val : ℤ)
        + cert.strong * (occupied (r.soft j) (height t).val : ℤ)
        + cert.extra * (occupied (extraCut r j branch) (height t).val : ℤ))
      = cert.sockets * (r.degree : ℤ) + cert.checks * (r.checks : ℤ) + cert.weak * (s.fi.val : ℤ)
        + cert.strong * (s.fj.val : ℤ)
        + cert.extra * ((∑ t ∈ checks, occupied (extraCut r j branch) (height t).val : ℕ) : ℤ) := by
    rw [← hdegree, ← hchecks, ← hweak, ← hstrong]
    simp only [Finset.sum_add_distrib, Nat.cast_sum, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [e1, e2] at hsum
  have e3 : cert.extra * ((∑ t ∈ checks, occupied (extraCut r j branch) (height t).val : ℕ) : ℤ)
      ≤ cert.extra * (extraRequired r j s branch : ℤ) :=
    mul_le_mul_of_nonpos_left (by exact_mod_cast hextra) hex
  have : (cert.denominator : ℤ) * ((ownFee r input i s + ∑ t ∈ checks, (size t).val * guardFee r input i s (height t).val : ℕ) : ℤ)
      ≤ (cert.denominator : ℤ) * (SensitivityLocalNumeric.entry output 2 i.val j.val : ℤ) := by
    rw [Nat.cast_add, mul_add]
    linarith
  exact_mod_cast le_of_mul_le_mul_left this (by exact_mod_cast hd)


