-- Prove2me | solution 1 for BN.strictMono_fin_to_nat_walk
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:37:20.906827+00:00
-- url     : https://prove2.me/submissions/535d5b80-5832-4b1c-8960-8c7dded284e9

import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Basic
import Definitions.hex_c5.hex_eb.Def_BN_TN_Truncated

set_option autoImplicit true
open BN
open Matrix
variable {ι κ : Type*}
open Finset Filter Metric
noncomputable section
namespace BN
theorem _root_.solution {n : ℕ} {c : Fin (n + 1) → ℕ} (hc : StrictMono c)
    (i : Fin (n + 1)) (d : ℕ) (hd : (i : ℕ) + d < n + 1) :
    c i + d ≤ c ⟨(i : ℕ) + d, hd⟩ := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hd' : (i : ℕ) + d < n + 1 := Nat.lt_of_succ_lt hd
    have heq : (⟨(i : ℕ) + d + 1, hd⟩ : Fin (n + 1)) = ⟨(i : ℕ) + (d + 1), hd⟩ := by
      ext; simp [Nat.add_assoc]
    have hlt : c ⟨(i : ℕ) + d, hd'⟩ < c ⟨(i : ℕ) + d + 1, hd⟩ := by
      refine hc ?_
      rw [Fin.lt_iff_val_lt_val]
      exact Nat.lt_succ_self _
    have := ih hd'
    rw [heq] at hlt
    omega
end BN
