-- Prove2me | solution 1 for BN.det_mul_eq_sum_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:37:27.677397+00:00
-- url     : https://prove2.me/submissions/81c50e5e-1528-42d7-b700-523002a7c387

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
theorem _root_.solution {k m : ℕ}
    (P : Matrix (Fin k) (Fin m) ℝ) (Q : Matrix (Fin m) (Fin k) ℝ) :
    (P * Q).det =
      ∑ p : Fin k → Fin m, (P.submatrix id p).det * ∏ i, Q (p i) i := by
  calc (P * Q).det
      = ∑ p : Fin k → Fin m, ∑ σ : Equiv.Perm (Fin k),
          Equiv.Perm.sign σ * ∏ i, P (σ i) (p i) * Q (p i) i := by
        simp only [det_apply', mul_apply, prod_univ_sum, mul_sum, Fintype.piFinset_univ]
        rw [sum_comm]
    _ = ∑ p : Fin k → Fin m, (P.submatrix id p).det * ∏ i, Q (p i) i := by
        refine sum_congr rfl fun p _ => ?_
        have hprod :
            (∑ σ : Equiv.Perm (Fin k),
                Equiv.Perm.sign σ * ∏ i, P (σ i) (p i) * Q (p i) i) =
              (∑ σ : Equiv.Perm (Fin k),
                Equiv.Perm.sign σ * ∏ i, P (σ i) (p i)) * ∏ i, Q (p i) i := by
          simp only [prod_mul_distrib]
          calc ∑ σ : Equiv.Perm (Fin k),
                Equiv.Perm.sign σ * ((∏ i, P (σ i) (p i)) * ∏ i, Q (p i) i)
              = ∑ σ : Equiv.Perm (Fin k),
                  (∏ i, Q (p i) i) * (Equiv.Perm.sign σ * ∏ i, P (σ i) (p i)) := by
                refine sum_congr rfl fun σ _ => ?_
                ring
            _ = (∏ i, Q (p i) i) *
                  ∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ * ∏ i, P (σ i) (p i) := by
                rw [← mul_sum]
            _ = (∑ σ : Equiv.Perm (Fin k),
                  Equiv.Perm.sign σ * ∏ i, P (σ i) (p i)) * ∏ i, Q (p i) i := by
                ring
        rw [hprod]
        congr 1
        simp [det_apply', submatrix_apply]
end BN
