-- Prove2me | Definitions.hex_3c.hex_82.Def_NCTBatch036
-- name    : NCTBatch036
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:16:32.652984+00:00
-- url     : https://prove2.me/theorems/3c820edf-1669-5917-962c-0400c795411d
-- title:
--   Loss operators and the magic square strategy
-- statement:
--   The winning condition of a linear constraint game can be expressed by positive loss operators. Pauli observables and the maximally entangled state realize the magic square strategy. These identities link the game constraints to relations between observables.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/LCS/MagicSquare/Strategy.lean
--   Companion modules in the same revision include MIPRE.LCS.WinningCondition, MIPRE.LCS.Pauli, MIPRE.LCS.EPR.

import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Definitions.hex_eb.hex_62.Def_NCTBatch027
import Definitions.hex_94.hex_aa.Def_NCTSof01
import Definitions.hex_f6.hex_4c.Def_NCTBatch035

/- MIPRE.LCS.WinningCondition -/
/-
Copyright (c) 2026 Sean Perazzolo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sean Perazzolo
-/









section

/-!
# Winning Condition and Loss Operators

This module defines the operator-valued winning and loss expressions attached to an LCS game
and a projector strategy.

Its main result is a sum-of-squares decomposition of the local loss operator, following the
paper's algebraic winning-condition identities.
-/

namespace MIPRE.LCS



variable {G : Layout} (game : Game G)
variable {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R]
variable (strat : ProjectorStrategy R G)

local notation "A[" i ", " j "]" => ProjectorStrategy.aliceObs strat i j
local notation "B[" j "]" => ProjectorStrategy.bobObs strat j
local notation "E[" i ", " x "]" => strat.E i x
local notation "F[" j ", " y "]" => strat.F j y
local notation "b[" i "]" => game.b i

/-- Paper-style notation for `ProjectorStrategy.aliceRowProd strat i`. -/
local notation "∏ₐ[" i "]" => ProjectorStrategy.aliceRowProd strat i

section LocalOperators
/-! ## Local Operators
This section defines the winning assignments for a constraint and the associated local winning
and loss operators.
-/

/-- The assignments satisfying equation `i` in the game `game`. -/
def winningAssignments (i : Fin G.r) : Finset (Layout.Assignment G i) :=
  Finset.univ.filter (fun α ↦ (∑ j : G.V i, (α j : ZMod 2)) = b[i])

/-- The local winning operator for a single edge `(i, j)`. -/
noncomputable def localWinningOperator (i : Fin G.r) (j : G.V i) : R :=
  ∑ x ∈ winningAssignments game i, E[i, x] * F[j, x j]

/-- The local loss operator for a single edge (i, j). -/
noncomputable def localLossOperator (i : Fin G.r) (j : G.V i) : R :=
  1 - localWinningOperator game strat i j

end LocalOperators

local notation "S[" i "]" => winningAssignments game i

section WinningProjectorIdentities
/-!
## Winning Projector Identities
Two local projector identities used in the sum-of-squares derivation.
-/

omit [StarModule ℂ R] in
set_option backward.isDefEq.respectTransparency false in
/-- Lemma 4.7.1: the sum of winning projectors equals the signed row-product expression. -/
lemma sum_winning_projectors_eq_row_observable (i : Fin G.r) :
  (∑ x ∈ S[i], E[i, x]) =
  (1/2 : ℂ) • (1 + (-1 : ℂ)^(b[i]).val • ∏ₐ[i]) := by
  classical
  have hsum_one := (strat.alice_ms i).sum_one
  let prodA : R := ∏ₐ[i]
  let rhs : R := (1/2 : ℂ) • (1 + (-1 : ℂ)^(b[i]).val • prodA)
  -- The key step: show per-projector equality, then sum
  suffices h : ∀ x : Layout.Assignment G i,
      (∑ y ∈ S[i], E[i, y]) * E[i, x] = rhs * E[i, x] by
    calc ∑ x ∈ S[i], E[i, x]
        = (∑ x ∈ S[i], E[i, x]) * 1 := by exact (mul_one _).symm
      _ = (∑ x ∈ S[i], E[i, x]) * ∑ x, E[i, x] := by rw [hsum_one]
      _ = ∑ x, (∑ y ∈ S[i], E[i, y]) * E[i, x] :=
            by rw [Finset.mul_sum]
      _ = ∑ x, rhs * E[i, x] := by
            apply Finset.sum_congr rfl
            intro x _
            exact h x
      _ = rhs * ∑ x, E[i, x] := by rw [← Finset.mul_sum]
      _ = rhs := by rw [hsum_one, mul_one]
  intro x
  -- LHS
  rw [IsMeasurementSystem.sum_mul_single (strat.alice_ms i) S[i] x]
  -- RHS: expand
  have hprod : prodA * E[i, x] =
      ((G.V i).attach.prod fun j ↦ (-1 : ℂ) ^ (x j).val) • E[i, x] :=
    ProjectorStrategy.aliceObs_noncommProd_mul_E strat i _ x
      (fun j _ j' _ _ ↦ ProjectorStrategy.aliceObs_commute strat i j j')
  have hsign : ((G.V i).attach.prod fun j ↦ (-1 : ℂ) ^ (x j).val) =
      (-1 : ℂ) ^ ((∑ j : G.V i, (x j : ZMod 2)).val) :=
    prod_sign_eq_sum_sign i x
  -- Expand rhs * E i x
  -- Directly compute both sides and match via sign_indicator
  conv_rhs =>
    unfold rhs
    rw [smul_mul_assoc, add_mul, one_mul, smul_mul_assoc, hprod, hsign, smul_add,
        smul_smul, smul_smul, ← add_smul]
  rw [sign_indicator (b[i]) (∑ j : G.V i, (x j : ZMod 2))]
  simp [winningAssignments, Finset.mem_filter]

omit [StarModule ℂ R] in
/-- Lemma 4.7.2: the marginal projector sum equals the signed local observable expression. -/
lemma sum_marginal_projectors_eq_half_one_add_aliceObs (i : Fin G.r) (j : G.V i) (y : ZMod 2) :
  (∑ x ∈ Finset.univ.filter (fun x : Layout.Assignment G i ↦ x j = y), E[i, x]) =
    (1 / 2 : ℂ) • (1 + (-1 : ℂ) ^ y.val • A[i, j]) := by
  classical
  let A : R := ∑ x ∈ Finset.univ.filter (fun x : Layout.Assignment G i ↦ x j = 0), E[i, x]
  let B : R := ∑ x ∈ Finset.univ.filter (fun x : Layout.Assignment G i ↦ x j = 1), E[i, x]
  -- inducedMeasurementSystem.sum_one gives A + B = 1 directly,
  -- replacing the manual partition argument (hnot + hpart)
  have hind := IsMeasurementSystem.induced
    (strat.E i) (strat.alice_ms i) (fun x ↦ x j)
  have hpart : A + B = 1 := by
    have h := hind.sum_one
    rw [sum_univ_zmod_two] at h
    simp only [inducedMeasurementSystem] at h
    exact h
  unfold ProjectorStrategy.aliceObs observableOfMeasurementSystem inducedMeasurementSystem
  rcases zmod_two_eq_zero_or_one y with rfl | rfl
  · change A = _
    simp only [ZMod.val_zero, pow_zero, one_smul]
    rw [← hpart]; module
  · change B = _
    simp only [zmod_two_val_one, pow_one]
    rw [← hpart]; module



end WinningProjectorIdentities

-- Helper: Alice row product is involutive (RP² = 1)
omit [StarModule ℂ R] in
lemma aliceRowProd_mul_self (i : Fin G.r) :
    ∏ₐ[i] * ∏ₐ[i] = 1 := by
  have hsum := (strat.alice_ms i).sum_one
  have hcomm :
      (((G.V i).attach : Set (G.V i)).Pairwise
        (fun j j' ↦
          Commute (ProjectorStrategy.aliceObs strat i j)
            (ProjectorStrategy.aliceObs strat i j'))) :=
    fun j _ j' _ _ ↦
      ProjectorStrategy.aliceObs_commute strat i j j'
  suffices h : ∀ x : Layout.Assignment G i,
      ∏ₐ[i] *
        ∏ₐ[i] *
          strat.E i x = strat.E i x by
    calc ∏ₐ[i] *
          ∏ₐ[i]
        = _ * 1 := (mul_one _).symm
      _ = _ * ∑ x, strat.E i x := by rw [hsum]
      _ = ∑ x, _ * strat.E i x :=
          Finset.mul_sum _ _ _
      _ = ∑ x, strat.E i x := by
          apply Finset.sum_congr rfl
          intro x _; exact h x
      _ = 1 := hsum
  intro x
  unfold ProjectorStrategy.aliceRowProd
  rw [mul_assoc,
      ProjectorStrategy.aliceObs_noncommProd_mul_E strat i _ x hcomm,
      Algebra.mul_smul_comm,
      ProjectorStrategy.aliceObs_noncommProd_mul_E strat i _ x hcomm,
      smul_smul]
  simp only [← Finset.prod_mul_distrib, ← pow_add, ← two_mul, pow_mul,
    neg_one_sq, one_pow, Finset.prod_const_one, one_smul]

section LocalLossSOS
/-!
## Local Loss SOS
This section derives the sum-of-squares decomposition of the local loss operator by a sequence
of private rewriting lemmas.
-/

omit [Algebra ℂ R] [StarModule ℂ R] in
lemma local_loss_sos_step1 (i : Fin G.r) (j : G.V i) :
  localLossOperator game strat i j =
    1 - ∑ y : ZMod 2, F[j, y] * (∑ x ∈ S[i].filter (fun x ↦ x j = y), E[i, x]) := by
  unfold localLossOperator localWinningOperator
  congr 1
  rw [show (∑ y : ZMod 2, F[j, y] * (∑ x ∈ S[i].filter (fun x ↦ x j = y), E[i, x]))
      = ∑ y : ZMod 2, ∑ x ∈ S[i].filter (fun x ↦ x j = y), E[i, x] * F[j, y] by
    congr 1; ext y
    rw [Finset.mul_sum]
    congr 1; ext x
    exact (strat.alice_bob_commute i ↑j x y).symm]
  rw [← Finset.sum_fiberwise S[i] (fun x ↦ x j) (fun x ↦ E[i, x] * F[j, x j])]
  congr 1; ext y
  apply Finset.sum_congr rfl
  intro x hx
  simp only [Finset.mem_filter] at hx
  rw [hx.2]

omit [StarModule ℂ R] in
lemma local_loss_sos_step2 (i : Fin G.r) (j : G.V i) :
    1 - ∑ y : ZMod 2, F[j, y] * (∑ x ∈ S[i].filter (fun x ↦ x j = y), E[i, x]) =
    1 - (1 / 4 : ℂ) • ∑ y : ZMod 2,
      F[j, y] * ((1 + (-1 : ℂ) ^ (b[i]).val • ∏ₐ[i]) *
                 (1 + (-1 : ℂ) ^ y.val • A[i, j])) := by
  classical
  congr 1
  -- Pull (1/4) scalar inside the RHS sum
  rw [Finset.smul_sum]
  -- Now both sides are ∑ y, ...; prove pointwise
  apply Finset.sum_congr rfl
  intro y _
  -- Rewrite the filtered sum as intersection via IsMeasurementSystem.sum_mul_sum
  rw [finset_filter_eq_inter_univ_filter, ← IsMeasurementSystem.sum_mul_sum (strat.alice_ms i)]
  -- Apply the winning-projector and marginal-projector identities.
  rw [sum_marginal_projectors_eq_half_one_add_aliceObs strat i j y] -- 4.7.2
  have h471 := sum_winning_projectors_eq_row_observable game strat i
  rw [show ∑ x ∈ S[i], E[i, x] = (1 / 2 : ℂ) • (1 + (-1 : ℂ) ^ (b[i]).val • ∏ₐ[i])
      from h471] -- 4.7.1
  -- Simplify: F * ((1/2 • P) * (1/2 • Q)) = (1/4) • (F * (P * Q))
  simp only [smul_mul_assoc, mul_smul_comm, ← smul_assoc]
  norm_num [mul_assoc]

omit [StarModule ℂ R] in
lemma local_loss_sos_step3 (i : Fin G.r) (j : G.V i) :
    1 - (1 / 4 : ℂ) • ∑ y : ZMod 2,
      F[j, y] * ((1 + (-1 : ℂ) ^ (b[i]).val • ∏ₐ[i]) *
                 (1 + (-1 : ℂ) ^ y.val • A[i, j])) =
    1 - (1 / 4 : ℂ) • ∑ y : ZMod 2,
      F[j, y] * (1 + (-1 : ℂ) ^ y.val • A[i, j] +
                 (-1 : ℂ) ^ (b[i]).val • ∏ₐ[i] +
                 ((-1 : ℂ) ^ y.val * (-1 : ℂ) ^ (b[i]).val) •
                   (∏ₐ[i] * A[i, j])) := by
  congr 1
  -- Strip (1/4) • scalar from both sides
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  congr 1
  -- Expand (1 + c_b • P) * (1 + c_y • A) by bilinearity,
  -- then reorder the four additive summands with abel.
  simp only [add_mul, mul_add, one_mul, mul_one,
             smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]
  abel

omit [StarModule ℂ R] in
lemma local_loss_sos_step4 (i : Fin G.r) (j : G.V i) :
    1 - (1 / 4 : ℂ) • ∑ y : ZMod 2,
      F[j, y] * (1 + (-1 : ℂ) ^ y.val • A[i, j] +
                 (-1 : ℂ) ^ (b[i]).val • ∏ₐ[i] +
                 ((-1 : ℂ) ^ y.val * (-1 : ℂ) ^ (b[i]).val) •
                   (∏ₐ[i] * A[i, j])) =
    1 - (1 / 4 : ℂ) • (1 + B[j] * A[i, j] +
                         (-1 : ℂ) ^ (b[i]).val • ∏ₐ[i] +
                         B[j] * ((-1 : ℂ) ^ (b[i]).val • (∏ₐ[i] * A[i, j]))) := by
  congr 1; congr 1
  -- Split ∑ y : ZMod 2 into y = 0 and y = 1
  rw [sum_univ_zmod_two]
  -- (-1)^0 = 1, (-1)^1 = -1
  simp only [ZMod.val_zero, pow_zero, one_smul, one_mul,
             zmod_two_val_one, pow_one, neg_smul, neg_mul]
  -- B[j] = F[j, 0] - F[j, 1]  and F[j, 0] + F[j, 1] = 1
  have ⟨hbob_inv, hone⟩ := ProjectorStrategy.bob_measurement_recover strat ↑j
  have hbob : B[j] = strat.F j 0 - strat.F j 1 := hbob_inv.symm
  -- Abbreviate for readability
  set F0 := F[j, 0]
  set F1 := F[j, 1]
  set Aj := A[i, j]
  set RP := ∏ₐ[i]
  set c := (-1 : ℂ) ^ (b[i]).val
  -- Distribute F * (four-term sum) and normalize negations
  simp only [mul_add, mul_neg, mul_smul_comm]
  -- Collect the 4 pairs using auxiliary identities
  have h1 : F0 * (1 : R) + F1 * 1 = 1 := by simp [hone]
  have h2 : F0 * Aj + -(F1 * Aj) = B[j] * Aj := by
    rw [← sub_eq_add_neg, ← sub_mul, ← hbob]
  have h3 : c • (F0 * RP) + c • (F1 * RP) = c • RP := by
    rw [← smul_add, ← add_mul, hone, one_mul]
  have h4 : c • (F0 * (RP * Aj)) + -(c • (F1 * (RP * Aj))) =
      c • (B[j] * (RP * Aj)) := by
    rw [← sub_eq_add_neg, ← smul_sub, ← sub_mul, ← hbob]
  -- Rearrange the 8 terms into the 4 pairs and apply the identities
  calc F0 * 1 + F0 * Aj + c • (F0 * RP) + c • (F0 * (RP * Aj)) +
       (F1 * 1 + -(F1 * Aj) + c • (F1 * RP) + -(c • (F1 * (RP * Aj))))
      = (F0 * 1 + F1 * 1) + (F0 * Aj + -(F1 * Aj)) +
        (c • (F0 * RP) + c • (F1 * RP)) +
        (c • (F0 * (RP * Aj)) + -(c • (F1 * (RP * Aj)))) := by abel
    _ = 1 + B[j] * Aj + c • RP + c • (B[j] * (RP * Aj)) := by
        rw [h1, h2, h3, h4]

omit [StarModule ℂ R] in
lemma local_loss_sos_step5 (i : Fin G.r) (j : G.V i) :
    1 - (1 / 4 : ℂ) • (1 + B[j] * A[i, j] + (-1 : ℂ) ^ (b[i]).val • ∏ₐ[i] +
      B[j] * ((-1 : ℂ) ^ (b[i]).val • (∏ₐ[i] * A[i, j]))) =
    (1 / 8 : ℂ) • (
      (1 - B[j] * A[i, j])^2 +
      (1 - (-1 : ℂ) ^ (b[i]).val • ∏ₐ[i])^2 +
      (1 - (-1 : ℂ) ^ (b[i]).val • (∏ₐ[i] * A[i, j] * B[j]))^2) := by
  -- Define O1, O2, O3 to make the expression more readable
  let O1 := B[j] * A[i, j]
  let O2 := (-1 : ℂ) ^ (b[i]).val • ∏ₐ[i]
  let O3 := (-1 : ℂ) ^ (b[i]).val • (∏ₐ[i] * A[i, j] * B[j])
  -- Rearange to be able to rewrite in terms of O1, O2, O3
  rw [mul_smul_comm, ← mul_assoc,
    (ProjectorStrategy.bobObs_commute_aliceRowProd strat i j).eq, mul_assoc]
  nth_rw 2 [(ProjectorStrategy.aliceObs_commute_bobObs strat i j j).symm.eq]
  rw [← mul_assoc]
  -- Perform the rewriting in terms of O1, O2, O3
  change 1 - (1 / 4 : ℂ) • (1 + O1 + O2 + O3) = (1/8 : ℂ) • ((1 - O1)^2 + (1 - O2)^2 + (1 - O3)^2)
  -- Lemmas about O1, O2, O3
  have hO1 : O1 * O1 = 1 := by
    unfold O1
    nth_rw 1 [(ProjectorStrategy.aliceObs_commute_bobObs strat i j j).symm.eq] -- B A = A B
    simp only [mul_assoc, ← mul_assoc B[↑j] B[↑j], one_mul,
      (ProjectorStrategy.isObservable_bobObs strat j).involutive,
      (ProjectorStrategy.isObservable_aliceObs strat i j).involutive]
  have hO2 : O2 * O2 = 1 := by
    unfold O2
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, aliceRowProd_mul_self strat i, sign_sq (b[i])]
    norm_num
  have hO3 : O3 * O3 = 1 := by
    unfold O3
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [sign_sq (b[i])]
    norm_num
    -- Goal: RP * A * B * (RP * A * B) = 1
    simp only [← mul_assoc]
    rw [← ProjectorStrategy.aliceObs_commute_aliceRowProd strat i j]
    rw [mul_assoc (A[i,j] * ∏ₐ[i]) B[j] ∏ₐ[i]]
    rw [(ProjectorStrategy.bobObs_commute_aliceRowProd strat i j).eq]
    rw [← mul_assoc ]
    rw [mul_assoc (A[i,j] * ∏ₐ[i] * ∏ₐ[i] * B[j]) A[i,j] B[j]]
    rw [ProjectorStrategy.aliceObs_commute_bobObs strat i j j]
    rw [← mul_assoc]
    simp only [aliceRowProd_mul_self, mul_one, mul_assoc,
      (ProjectorStrategy.isObservable_aliceObs strat i j).involutive,
      (ProjectorStrategy.isObservable_bobObs strat j).involutive]
  -- expand the square on RHS
  simp only [sq, sub_mul, mul_sub, one_mul, mul_one]
  rw [hO1, hO2, hO3]
  module




omit [StarModule ℂ R] in
/-- The Sum of Squares decomposition of the local loss operator. -/
theorem localLossOperator_sos (i : Fin G.r) (j : G.V i) :
  localLossOperator game strat i j =
    (1/8 : ℂ) • (
      (1 - B[j] * A[i, j])^2 +
      (1 - (-1 : ℂ)^(b[i]).val • ∏ₐ[i])^2 +
      (1 - (-1 : ℂ)^(b[i]).val • (∏ₐ[i] * A[i, j] * B[j]))^2
    ) := by
  rw [local_loss_sos_step1 game strat i j,
      local_loss_sos_step2 game strat i j,
      local_loss_sos_step3 game strat i j,
      local_loss_sos_step4 game strat i j,
      local_loss_sos_step5 game strat i j]

end LocalLossSOS

section GlobalOperators
/-! ## Global Operators
The overall winning and loss operators are obtained by averaging the local quantities over the
question graph of the game.
-/

/-- The total winning operator `v` is the average of the local winning operators. -/
noncomputable def winningOperator : R :=
  ∑ i : Fin G.r, ∑ j : G.V i,
  let normalization : ℂ := (G.r * (G.V i).card : ℕ)
  (1 / normalization) • localWinningOperator game strat i j

/-- The total Loss Operator `1 - v`. -/
noncomputable def lossOperator : R :=
  1 - winningOperator game strat

end GlobalOperators

end MIPRE.LCS

end

/- MIPRE.LCS.Pauli -/
/-
Copyright (c) 2026 Sean Perazzolo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sean Perazzolo
-/




section

/-!
# Pauli Matrices

This module defines the single-qubit Pauli matrices `Pauli.I`, `Pauli.X`, `Pauli.Y`,
`Pauli.Z`, together with their multiplication table, anticommutation relations, and
observable structure. It also records the Kronecker-product lemmas used to combine
commuting or anticommuting pairs into commuting two-qubit observables.
-/

namespace MIPRE.LCS

open Matrix
open scoped Kronecker

namespace Pauli

/-- The 2 × 2 identity matrix. -/
def I : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 1]

/-- The Pauli `X` (bit-flip) matrix. -/
def X : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- The Pauli `Y` matrix. -/
def Y : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- The Pauli `Z` (phase-flip) matrix. -/
def Z : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

lemma I_eq_one : I = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i
  · fin_cases j <;> simp [I]
  · fin_cases j <;> simp [I]

lemma I_comm_left (P : Matrix (Fin 2) (Fin 2) ℂ) : Commute I P := by
  rw [I_eq_one]; exact Commute.one_left P

lemma I_comm_right (P : Matrix (Fin 2) (Fin 2) ℂ) : Commute P I := by
  rw [I_eq_one]; exact Commute.one_right P

lemma I_mul_self : I * I = 1 := by
  ext i j
  fin_cases i
  · fin_cases j <;> simp [I]
  · fin_cases j <;> simp [I]

lemma X_mul_self : X * X = 1 := by
  ext i j
  fin_cases i
  · fin_cases j <;> simp [X]
  · fin_cases j <;> simp [X]

lemma Y_mul_self : Y * Y = 1 := by
  ext i j
  fin_cases i
  · fin_cases j <;> simp [Y]
  · fin_cases j <;> simp [Y]

lemma Z_mul_self : Z * Z = 1 := by
  ext i j
  fin_cases i
  · fin_cases j <;> simp [Z]
  · fin_cases j <;> simp [Z]

lemma star_I : star I = I := by
  ext i j
  fin_cases i
  · fin_cases j <;> simp [I, Matrix.star_apply]
  · fin_cases j <;> simp [I, Matrix.star_apply]

lemma star_X : star X = X := by
  ext i j
  fin_cases i
  · fin_cases j <;> simp [X, Matrix.star_apply]
  · fin_cases j <;> simp [X, Matrix.star_apply]

lemma star_Y : star Y = Y := by
  ext i j
  fin_cases i
  · fin_cases j <;> simp [Y, Matrix.star_apply]
  · fin_cases j <;> simp [Y, Matrix.star_apply]

lemma star_Z : star Z = Z := by
  ext i j
  fin_cases i
  · fin_cases j <;> simp [Z, Matrix.star_apply]
  · fin_cases j <;> simp [Z, Matrix.star_apply]

lemma X_mul_Y : X * Y = Complex.I • Z := by
  ext i j
  fin_cases i
  · fin_cases j <;> simp [X, Y, Z]
  · fin_cases j <;> simp [X, Y, Z]

lemma Y_mul_X : Y * X = (-Complex.I) • Z := by
  ext i j
  fin_cases i
  · fin_cases j <;> simp [X, Y, Z]
  · fin_cases j <;> simp [X, Y, Z]

lemma X_mul_Z : X * Z = (-Complex.I) • Y := by
  ext i j
  fin_cases i
  · fin_cases j <;> simp [X, Y, Z]
  · fin_cases j <;> simp [X, Y, Z]

lemma Z_mul_X : Z * X = Complex.I • Y := by
  ext i j
  fin_cases i
  · fin_cases j <;> simp [X, Y, Z]
  · fin_cases j <;> simp [X, Y, Z]

lemma Y_mul_Z : Y * Z = Complex.I • X := by
  ext i j
  fin_cases i
  · fin_cases j <;> simp [X, Y, Z]
  · fin_cases j <;> simp [X, Y, Z]

lemma Z_mul_Y : Z * Y = (-Complex.I) • X := by
  ext i j
  fin_cases i
  · fin_cases j <;> simp [X, Y, Z]
  · fin_cases j <;> simp [X, Y, Z]

lemma X_anticomm_Y : X * Y = -(Y * X) := by
  rw [Y_mul_X, X_mul_Y]
  simp

lemma X_anticomm_Z : X * Z = -(Z * X) := by
  rw [Z_mul_X, X_mul_Z]
  simp

lemma Y_anticomm_Z : Y * Z = -(Z * Y) := by
  rw [Z_mul_Y, Y_mul_Z]
  simp

lemma isObservable_I : IsObservable I where
  involutive := I_mul_self
  self_adjoint := star_I

lemma isObservable_X : IsObservable X where
  involutive := X_mul_self
  self_adjoint := star_X

lemma isObservable_Y : IsObservable Y where
  involutive := Y_mul_self
  self_adjoint := star_Y

lemma isObservable_Z : IsObservable Z where
  involutive := Z_mul_self
  self_adjoint := star_Z

end Pauli

lemma commute_kronecker_of_commute {A B C D : Matrix (Fin 2) (Fin 2) ℂ}
    (hAC : Commute A C) (hBD : Commute B D) :
    Commute (A ⊗ₖ B) (C ⊗ₖ D) := by
  unfold Commute SemiconjBy at hAC hBD ⊢
  calc
    (A ⊗ₖ B) * (C ⊗ₖ D) = (A * C) ⊗ₖ (B * D) := by rw [mul_kronecker_mul]
    _ = (C * A) ⊗ₖ (D * B) := by rw [hAC, hBD]
    _ = (C ⊗ₖ D) * (A ⊗ₖ B) := by rw [mul_kronecker_mul]

lemma commute_kronecker_of_anticomm {A B C D : Matrix (Fin 2) (Fin 2) ℂ}
    (hAC : A * C = -(C * A)) (hBD : B * D = -(D * B)) :
    Commute (A ⊗ₖ B) (C ⊗ₖ D) := by
  unfold Commute SemiconjBy
  calc
    (A ⊗ₖ B) * (C ⊗ₖ D) = (A * C) ⊗ₖ (B * D) := by rw [mul_kronecker_mul]
    _ = (-(C * A)) ⊗ₖ (-(D * B)) := by rw [hAC, hBD]
    _ = (((-1 : ℂ) • (C * A)) ⊗ₖ ((-1 : ℂ) • (D * B))) := by simp
    _ = (C * A) ⊗ₖ (D * B) := by
      rw [smul_kronecker, kronecker_smul]
      simp
    _ = (C ⊗ₖ D) * (A ⊗ₖ B) := by rw [mul_kronecker_mul]

lemma IsObservable.kronecker {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : IsObservable A) (hB : IsObservable B) :
    IsObservable (A ⊗ₖ B) where
  involutive := by
    change (A ⊗ₖ B) * (A ⊗ₖ B) = 1
    rw [← mul_kronecker_mul, hA.involutive, hB.involutive, one_kronecker_one]
  self_adjoint := by
    have hA_ct : Aᴴ = A := by
      simpa [star_eq_conjTranspose] using hA.self_adjoint
    have hB_ct : Bᴴ = B := by
      simpa [star_eq_conjTranspose] using hB.self_adjoint
    simp [conjTranspose_kronecker, hA_ct, hB_ct, star_eq_conjTranspose]

end MIPRE.LCS

end

/- MIPRE.LCS.EPR -/
/-
Copyright (c) 2026 Sean Perazzolo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sean Perazzolo
-/




section

/-!
# EPR Extraction for LCS Relation Terms

This module contains the EPR/vectorization algebra and SOS extraction lemmas
used to turn perfect local LCS play into local matrix identities.  The EPR
vector is intentionally unnormalized:
$$
  \Omega = \sum_a e_a \otimes e_a,
$$
since the arguments only use annihilation and injectivity.

The basic EPR identities are:

* `kronecker_mulVec_epr`, computing the action of a two-sided Kronecker product:
  $$
    ((M \otimes N)\Omega)_{a,b} = \sum_k M_{a,k}N_{b,k}.
  $$
* `kronecker_mulVec_epr_eq_zero_iff`, converting EPR annihilation into the local
  matrix equation
  $$
    (M \otimes N)\Omega = 0 \quad\Longleftrightarrow\quad MN^T = 0.
  $$
* `bipartiteAliceLift_mulVec_epr_eq_zero_iff`,
  `one_sub_kronecker_mulVec_epr_eq_zero_iff`,
  `bipartiteAliceLift_one_sub_smul_mulVec_epr_eq_zero_iff`, and
  `one_sub_smul_kronecker_mulVec_epr_eq_zero_iff`, which are the specialized
  injectivity forms used for bipartite Alice/Bob lifts.

The LCS-specific part defines the three SOS relation terms
`sosConsistencyTerm`, `sosRowTerm`, and `sosProductTerm`, together with their
square-sum `sosSquareSum`.  The extraction pipeline is:

* `local_loss_kills_epr_sos_sum`: a local loss operator killing $\Omega$ rewrites
  to the scaled SOS square-sum killing $\Omega$.
* `sos_sum_kills_epr_implies_terms_kill_epr`: positivity for self-adjoint
  squares gives the three individual relation annihilations.
* `consistency_of_epr_annihilates`, `row_relation_of_epr_annihilates`, and
  `product_relation_of_epr_annihilates`: the EPR identities remove $\Omega$ and
  produce the corresponding local matrix equations.
* `local_matrix_identities_of_local_loss_annihilate_epr`: the final bundled
  theorem, extracting all three local matrix identities directly from local-loss
  annihilation on $\Omega$.
-/

namespace MIPRE.LCS


open Matrix
open scoped Kronecker

section EPRVector
/-!
## The Unnormalized EPR Vector

The vector `eprVec n` is the coordinate function of
$\Omega = \sum_{a : n} e_a \otimes e_a$.
-/

/-- The unnormalized EPR vector $\Omega = \sum_a e_a \otimes e_a$, as a
function on pairs. -/
noncomputable def eprVec
    (n : Type*) [Fintype n] [DecidableEq n] : (n × n) → ℂ :=
  fun ab ↦ if ab.1 = ab.2 then 1 else 0

/-- Summing a function over the diagonal of `n × n` is the same as summing it
over `n`.

This private helper is the finite-support calculation behind the formula
$$
  (M \otimes N)\Omega = \sum_k M_{\_,k} N_{\_,k}.
$$
-/
lemma sum_pair_diag
    {n : Type*} [Fintype n] [DecidableEq n] (f : n → n → ℂ) :
    (∑ x : n × n, if x.1 = x.2 then f x.1 x.2 else 0) = ∑ k : n, f k k := by
  classical
  rw [← Finset.sum_filter]
  have hdiag :
      (Finset.univ.filter fun x : n × n ↦ x.1 = x.2) =
        (Finset.univ : Finset n).diag := by
    ext x
    simp [Finset.mem_diag]
  rw [hdiag]
  simp only [
    (Finset.sum_diag (s := Finset.univ) (f := fun x : n × n ↦ f x.1 x.2))
  ]

end EPRVector

section KroneckerEPR
/-!
## Kronecker Products Acting on EPR

This section proves the two core matrix identities.  The first computes the
action of a two-sided Kronecker product on $\Omega$.  The second converts
annihilation of $\Omega$ into the local matrix equation $M N^T = 0$.
-/

/-- Action of a two-sided Kronecker product on the unnormalized EPR vector:
$$
  ((M \otimes N)\Omega)_{a,b} =
    \sum_k M_{a,k} N_{b,k}.
$$
-/
lemma kronecker_mulVec_epr
    (n : Type*) [Fintype n] [DecidableEq n]
    (M N : Matrix n n ℂ) :
    (M ⊗ₖ N) *ᵥ (eprVec n)
      =
    fun ab ↦ ∑ k : n, M ab.1 k * N ab.2 k := by
  ext ab
  simpa [Matrix.mulVec, dotProduct, eprVec, mul_assoc] using
    sum_pair_diag (n := n) (fun k l ↦ M ab.1 k * N ab.2 l)

/-- The EPR vector turns two-sided annihilation into a local matrix identity:
$$
  (M \otimes N)\Omega = 0 \quad\Longleftrightarrow\quad M N^T = 0.
$$
-/
lemma kronecker_mulVec_epr_eq_zero_iff
    (n : Type*) [Fintype n] [DecidableEq n]
    (M N : Matrix n n ℂ) :
    (M ⊗ₖ N) *ᵥ (eprVec n) = 0 ↔
      M * Nᵀ = 0 := by
  constructor
  · intro h
    ext a b
    have h_ab := congrFun h (a, b)
    simpa [kronecker_mulVec_epr, Matrix.mul_apply, Matrix.transpose_apply] using h_ab
  · intro h
    ext ab
    have h_ab := congrFun (congrFun h ab.1) ab.2
    simpa [kronecker_mulVec_epr, Matrix.mul_apply, Matrix.transpose_apply] using h_ab

/-- A matrix acting on Alice's side annihilates EPR iff the matrix is zero:
$$
  (M \otimes I)\Omega = 0 \quad\Longleftrightarrow\quad M = 0.
$$
-/
lemma bipartiteAliceLift_mulVec_epr_eq_zero_iff
    (n : Type*) [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) :
    (bipartiteAliceLift M) *ᵥ (eprVec n) = 0 ↔ M = 0 := by
  rw [bipartiteAliceLift, kronecker_mulVec_epr_eq_zero_iff]
  simp

/-- The relation term $1 - M \otimes N$ annihilates EPR precisely when
$$
  M N^T = I.
$$
-/
lemma one_sub_kronecker_mulVec_epr_eq_zero_iff
    (n : Type*) [Fintype n] [DecidableEq n]
    (M N : Matrix n n ℂ) :
    (1 - M ⊗ₖ N) *ᵥ (eprVec n) = 0 ↔
      M * Nᵀ = 1 := by
  constructor
  · intro h
    ext a b
    have h_ab := congrFun h (a, b)
    have h_eq :
        eprVec n (a, b) - (∑ x, M a x * N b x) = 0 := by
      simpa [Matrix.sub_mulVec, Matrix.one_mulVec, kronecker_mulVec_epr] using h_ab
    have h_sum : (∑ x, M a x * N b x) = eprVec n (a, b) :=
      (sub_eq_zero.mp h_eq).symm
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, eprVec] using h_sum
  · intro h
    ext ab
    have h_ab := congrFun (congrFun h ab.1) ab.2
    have h_eq :
        eprVec n ab - (∑ x, M ab.1 x * N ab.2 x) = 0 := by
      apply sub_eq_zero.mpr
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, eprVec] using h_ab.symm
    simpa [Matrix.sub_mulVec, Matrix.one_mulVec, kronecker_mulVec_epr] using h_eq

end KroneckerEPR

section BipartiteLiftAlgebra
/-!
## Algebra of Bipartite Lifts

The observable strategy files define Alice and Bob lifts as $A \otimes I$ and
$I \otimes B$.  This section records the small collection of rewrite lemmas
needed to turn global bipartite relation terms into local matrix equations.
-/

/-- Multiplying Bob's lift by Alice's lift gives the two-sided Kronecker product:
$$
  (I \otimes B)(A \otimes I) = A \otimes B.
$$
-/
lemma bipartiteBobLift_mul_bipartiteAliceLift
    (n : Type*) [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) :
    bipartiteBobLift B * bipartiteAliceLift A = A ⊗ₖ B := by
  change ((1 : Matrix n n ℂ) ⊗ₖ B) * (A ⊗ₖ (1 : Matrix n n ℂ)) = A ⊗ₖ B
  rw [← mul_kronecker_mul, one_mul, mul_one]

/-- Alice lifts preserve multiplication:
$$
  (A \otimes I)(B \otimes I) = (AB) \otimes I.
$$
-/
lemma bipartiteAliceLift_mul
    (n : Type*) [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) :
    bipartiteAliceLift A * bipartiteAliceLift B = bipartiteAliceLift (A * B) := by
  change (A ⊗ₖ (1 : Matrix n n ℂ)) * (B ⊗ₖ (1 : Matrix n n ℂ)) =
    (A * B) ⊗ₖ (1 : Matrix n n ℂ)
  rw [← mul_kronecker_mul, mul_one]

/-- Multiplying Alice's lift by Bob's lift gives the two-sided Kronecker product:
$$
  (A \otimes I)(I \otimes B) = A \otimes B.
$$
-/
lemma bipartiteAliceLift_mul_bipartiteBobLift
    (n : Type*) [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) :
    bipartiteAliceLift A * bipartiteBobLift B = A ⊗ₖ B := by
  change (A ⊗ₖ (1 : Matrix n n ℂ)) * ((1 : Matrix n n ℂ) ⊗ₖ B) = A ⊗ₖ B
  rw [← mul_kronecker_mul, mul_one, one_mul]

/-- Alice lifting commutes with the affine expression $1 - cM$:
$$
  (1 - cM) \otimes I = 1 - c (M \otimes I).
$$
-/
lemma bipartiteAliceLift_one_sub_smul
    (n : Type*) [Fintype n] [DecidableEq n]
    (c : ℂ) (M : Matrix n n ℂ) :
    bipartiteAliceLift (1 - c • M) =
      1 - c • bipartiteAliceLift M := by
  ext ab cd
  rcases ab with ⟨a₁, a₂⟩
  rcases cd with ⟨d₁, d₂⟩
  by_cases h₁ : a₁ = d₁ <;> by_cases h₂ : a₂ = d₂ <;>
    simp [bipartiteAliceLift, h₁, h₂, Prod.ext_iff]

/-- EPR injectivity for an affine Alice-side relation:
$$
  (1 - c(M \otimes I))\Omega = 0
    \quad\Longleftrightarrow\quad
  1 - cM = 0.
$$
-/
lemma bipartiteAliceLift_one_sub_smul_mulVec_epr_eq_zero_iff
    (n : Type*) [Fintype n] [DecidableEq n]
    (c : ℂ) (M : Matrix n n ℂ) :
    (1 - c • bipartiteAliceLift M) *ᵥ (eprVec n) = 0 ↔
      1 - c • M = 0 := by
  rw [← bipartiteAliceLift_one_sub_smul]
  exact bipartiteAliceLift_mulVec_epr_eq_zero_iff n (1 - c • M)

/-- EPR injectivity for a scalar multiple of a two-sided Kronecker product:
$$
  (1 - c(M \otimes N))\Omega = 0
    \quad\Longleftrightarrow\quad
  c(MN^T) = I.
$$
-/
lemma one_sub_smul_kronecker_mulVec_epr_eq_zero_iff
    (n : Type*) [Fintype n] [DecidableEq n]
    (c : ℂ) (M N : Matrix n n ℂ) :
    (1 - c • (M ⊗ₖ N)) *ᵥ (eprVec n) = 0 ↔
      c • (M * Nᵀ) = 1 := by
  rw [← Matrix.smul_kronecker c M N, one_sub_kronecker_mulVec_epr_eq_zero_iff]
  simp

end BipartiteLiftAlgebra


section LCSSOSTerms
/-!
## SOS Relation Terms and Main EPR Pipeline

This section packages the three relation terms from `localLossOperator_sos`, their
square-sum, and the three extraction stages: loss kills `Ω`, the SOS terms kill
`Ω`, and the local matrix identities follow.
-/

variable {G : Layout}
variable (game : Game G)
variable (n : Type*) [Fintype n] [DecidableEq n]
variable (strat : ProjectorStrategy (Matrix (n × n) (n × n) ℂ) G)

local notation "Ω" => eprVec n
local notation "A[" i ", " j "]" => ProjectorStrategy.aliceObs strat i j
local notation "B[" j "]" => ProjectorStrategy.bobObs strat j
local notation "b[" i "]" => game.b i

/-- Paper-style notation for `ProjectorStrategy.aliceRowProd strat i`. -/
local notation "∏ₐ[" i "]" => ProjectorStrategy.aliceRowProd strat i

/-- The consistency SOS relation term. -/
noncomputable def sosConsistencyTerm
    (i : Fin G.r) (j : G.V i) : Matrix (n × n) (n × n) ℂ :=
  1 - B[↑j] * A[i, j]

/-- The row-product SOS relation term. -/
noncomputable def sosRowTerm
    (i : Fin G.r) : Matrix (n × n) (n × n) ℂ :=
  1 - (-1 : ℂ) ^ b[i].val • ∏ₐ[i]

/-- The product SOS relation term. -/
noncomputable def sosProductTerm
    (i : Fin G.r) (j : G.V i) : Matrix (n × n) (n × n) ℂ :=
  1 - (-1 : ℂ) ^ b[i].val • (∏ₐ[i] * A[i, j] * B[↑j])

/-- The sum of squares appearing in the local-loss SOS decomposition. -/
noncomputable def sosSquareSum
    (i : Fin G.r) (j : G.V i) : Matrix (n × n) (n × n) ℂ :=
  (sosConsistencyTerm n strat i j) ^ 2 +
    (sosRowTerm game n strat i) ^ 2 +
    (sosProductTerm game n strat i j) ^ 2

section Stage1
/-!
### Stage 1: Local Loss ⇒ Scaled SOS Square-Sum
-/

/-- The part of the SOS pipeline that is purely a rewrite: if the local loss annihilates EPR,
then the SOS expression from `localLossOperator_sos` annihilates EPR.  Extracting each individual
square term from this sum requires a positivity/norm argument.

In symbols, this is the formal rewrite step
$$
  L_{ij}\Omega = 0
    \quad\Longrightarrow\quad
  \frac18\,(T_1^2 + T_2^2 + T_3^2)\Omega = 0,
$$
where the three $T_k$ are the SOS relation terms from `localLossOperator_sos`.
-/
lemma local_loss_kills_epr_sos_sum
    (i : Fin G.r) (j : G.V i)
    (hLoss :
      localLossOperator game strat i j *ᵥ Ω = 0) :
    ((1 / 8 : ℂ) • sosSquareSum game n strat i j) *ᵥ Ω = 0 := by
  simpa [localLossOperator_sos, sosSquareSum, sosConsistencyTerm, sosRowTerm,
    sosProductTerm] using hLoss

end Stage1

section Stage2
/-!
### Stage 2: Scaled SOS Square-Sum ⇒ Individual SOS-Term Annihilation
-/

/-- A noncommutative product of pairwise commuting self-adjoint matrices is self-adjoint:
if every factor satisfies $f_x^* = f_x$, then
$$
  \left(\prod_{x \in s} f_x\right)^* = \prod_{x \in s} f_x .
$$
This is the generic finite-product input used below to show that Alice's row product is
self-adjoint, which is needed before the SOS square-sum can be split into individual
annihilation relations.
-/
lemma noncommProd_conjTranspose_eq_self
    {ι m : Type*} [Fintype m] [DecidableEq m]
    (s : Finset ι) (f : ι → Matrix m m ℂ)
    (comm : (s : Set ι).Pairwise fun x y ↦ Commute (f x) (f y))
    (hself : ∀ x ∈ s, (f x)ᴴ = f x) :
    (s.noncommProd f comm)ᴴ = s.noncommProd f comm := by
  classical
  induction s using Finset.cons_induction_on with
  | empty =>
      simp [Finset.noncommProd_empty]
  | cons a s ha ih =>
      rw [Finset.noncommProd_cons]
      rw [Matrix.conjTranspose_mul]
      rw [hself a (Finset.mem_cons_self a s)]
      have ih' :
          (s.noncommProd f (comm.mono fun _ hx ↦ Finset.mem_cons.2 (.inr hx)))ᴴ =
            s.noncommProd f (comm.mono fun _ hx ↦ Finset.mem_cons.2 (.inr hx)) := by
        exact ih _ (fun x hx ↦ hself x (Finset.mem_cons.2 (.inr hx)))
      rw [ih']
      have hcomm :
          Commute (f a)
            (s.noncommProd f (comm.mono fun _ hx ↦ Finset.mem_cons.2 (.inr hx))) := by
        apply Finset.noncommProd_commute
        intro y hy
        exact comm (Finset.mem_cons_self a s) (Finset.mem_cons.2 (.inr hy)) (by
          intro h
          exact ha (by simpa [h] using hy))
      exact hcomm.symm.eq

/-- Alice's row product is self-adjoint:
$$
  \operatorname{Row}_i(A)^* = \operatorname{Row}_i(A).
$$
It packages the observable self-adjointness of the individual row entries and their
within-row commutativity.  This is useful for proving that the row SOS term
$1 - (-1)^{b_i}\operatorname{Row}_i(A)$ is self-adjoint.
-/
lemma alice_row_prod_conjTranspose_eq_self
    (i : Fin G.r) :
    (∏ₐ[i])ᴴ = ∏ₐ[i] := by
  unfold ProjectorStrategy.aliceRowProd
  apply noncommProd_conjTranspose_eq_self
  intro j _
  simpa [star_eq_conjTranspose] using
    (ProjectorStrategy.isObservable_aliceObs strat i j).self_adjoint

/-- The LCS sign attached to row $i$ is real:
$$
  \overline{(-1)^{b_i}} = (-1)^{b_i}.
$$
This small scalar fact is used when taking adjoints of signed relation terms such as
$1 - (-1)^{b_i}T$ in the Stage 2 self-adjointness checks.
-/
lemma sign_star_eq_self {G : Layout} (game : Game G) (i : Fin G.r) :
    star ((-1 : ℂ) ^ (game.b i).val) = (-1 : ℂ) ^ (game.b i).val := by
  rcases zmod_two_eq_zero_or_one (game.b i) with hb | hb <;> simp [hb]

/-- If $c$ is real and $T$ is self-adjoint, then the affine relation
$1 - cT$ is self-adjoint:
$$
  (1 - cT)^* = 1 - cT .
$$
This avoids repeating the adjoint calculation for both signed SOS relation terms in
Stage 2.
-/
lemma one_sub_smul_conjTranspose_eq_self
    {m : Type*} [DecidableEq m]
    (c : ℂ) (T : Matrix m m ℂ)
    (hc : star c = c) (hT : Tᴴ = T) :
    (1 - c • T)ᴴ = 1 - c • T := by
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, hc, hT]

/-- The consistency SOS relation term is self-adjoint:
$$
  (1 - B_jA_{ij})^* = 1 - B_jA_{ij}.
$$
The proof uses that Alice and Bob observables are self-adjoint and commute.  This is one
of the three self-adjointness hypotheses required to turn
$(T_1^2 + T_2^2 + T_3^2)\Omega = 0$ into $T_1\Omega = 0$.
-/
lemma sos_consistency_term_conjTranspose_eq_self
    (i : Fin G.r) (j : G.V i) :
    (sosConsistencyTerm n strat i j)ᴴ =
      sosConsistencyTerm n strat i j := by
  have hA : A[i, j]ᴴ = A[i, j] := by
    simpa [star_eq_conjTranspose] using
      (ProjectorStrategy.isObservable_aliceObs strat i j).self_adjoint
  have hB : B[↑j]ᴴ = B[↑j] := by
    simpa [star_eq_conjTranspose] using
      (ProjectorStrategy.isObservable_bobObs strat ↑j).self_adjoint
  unfold sosConsistencyTerm
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul, hA, hB]
  rw [(ProjectorStrategy.aliceObs_commute_bobObs strat i j ↑j).eq]

/-- The product inside the third SOS relation is self-adjoint:
$$
  \bigl(\operatorname{Row}_i(A) A_{ij} B_j\bigr)^*
    = \operatorname{Row}_i(A) A_{ij} B_j .
$$
It combines self-adjointness of the row product, Alice entry, and Bob entry with the local
commutation rules.  This is the key input for showing that the signed product SOS term
$1 - (-1)^{b_i}\operatorname{Row}_i(A)A_{ij}B_j$ is self-adjoint.
-/
lemma sos_product_core_conjTranspose_eq_self
    (i : Fin G.r) (j : G.V i) :
    (∏ₐ[i] * A[i, j] * B[↑j])ᴴ = ∏ₐ[i] * A[i, j] * B[↑j] := by
  have hRow : (∏ₐ[i])ᴴ = ∏ₐ[i] := alice_row_prod_conjTranspose_eq_self n strat i
  have hA : A[i, j]ᴴ = A[i, j] := by
    simpa [star_eq_conjTranspose] using
      (ProjectorStrategy.isObservable_aliceObs strat i j).self_adjoint
  have hB : B[↑j]ᴴ = B[↑j] := by
    simpa [star_eq_conjTranspose] using
      (ProjectorStrategy.isObservable_bobObs strat ↑j).self_adjoint
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hRow, hA, hB]
  calc
    B[↑j] * (A[i, j] * ∏ₐ[i]) = B[↑j] * (∏ₐ[i] * A[i, j]) := by
          rw [(ProjectorStrategy.aliceObs_commute_aliceRowProd strat i j).eq]
    _ = (B[↑j] * ∏ₐ[i]) * A[i, j] := by
          rw [Matrix.mul_assoc]
    _ = (∏ₐ[i] * B[↑j]) * A[i, j] := by
          rw [(ProjectorStrategy.bobObs_commute_aliceRowProd strat i j).eq]
    _ = ∏ₐ[i] * (B[↑j] * A[i, j]) := by
          rw [Matrix.mul_assoc]
    _ = ∏ₐ[i] * (A[i, j] * B[↑j]) := by
          rw [(ProjectorStrategy.aliceObs_commute_bobObs strat i j ↑j).eq]
    _ = ∏ₐ[i] * A[i, j] * B[↑j] := by
          rw [Matrix.mul_assoc]

/-- If the scaled SOS square-sum annihilates EPR, then each individual SOS relation term
annihilates EPR:
$$
  \frac18(T_1^2 + T_2^2 + T_3^2)\Omega = 0
    \quad\Longrightarrow\quad
  T_1\Omega = T_2\Omega = T_3\Omega = 0 .
$$
Here $T_1 = 1 - B_jA_{ij}$, $T_2 = 1 - (-1)^{b_i}\operatorname{Row}_i(A)$, and
$T_3 = 1 - (-1)^{b_i}\operatorname{Row}_i(A)A_{ij}B_j$.  This is the positivity step
that bridges the rewritten local-loss SOS identity from Stage 1 to the concrete local
matrix identities extracted in Stage 3.
-/
lemma sos_sum_kills_epr_implies_terms_kill_epr
    (i : Fin G.r) (j : G.V i)
    (h :
      ((1 / 8 : ℂ) • sosSquareSum game n strat i j) *ᵥ Ω = 0) :
    sosConsistencyTerm n strat i j *ᵥ Ω = 0 ∧
      sosRowTerm game n strat i *ᵥ Ω = 0 ∧
      sosProductTerm game n strat i j *ᵥ Ω = 0 := by
  let T₁ : Matrix (n × n) (n × n) ℂ := sosConsistencyTerm n strat i j
  let T₂ : Matrix (n × n) (n × n) ℂ := sosRowTerm game n strat i
  let T₃ : Matrix (n × n) (n × n) ℂ := sosProductTerm game n strat i j
  have hsum : (T₁ ^ 2 + T₂ ^ 2 + T₃ ^ 2) *ᵥ Ω = 0 := by
    have hscaled :
        (1 / 8 : ℂ) • (sosSquareSum game n strat i j *ᵥ Ω) = 0 := by
      simpa only [Matrix.smul_mulVec] using h
    rcases smul_eq_zero.mp hscaled with hcoef | hzero
    · norm_num at hcoef
    · simpa [T₁, T₂, T₃, sosSquareSum] using hzero
  have hT₁ : T₁ᴴ = T₁ := by
    simpa [T₁] using sos_consistency_term_conjTranspose_eq_self n strat i j
  have hT₂ : T₂ᴴ = T₂ := by
    simpa [T₂, sosRowTerm] using one_sub_smul_conjTranspose_eq_self
      ((-1 : ℂ) ^ b[i].val)
      ∏ₐ[i]
      (sign_star_eq_self game i)
      (alice_row_prod_conjTranspose_eq_self n strat i)
  have hT₃ : T₃ᴴ = T₃ := by
    simpa [T₃, sosProductTerm] using one_sub_smul_conjTranspose_eq_self
      ((-1 : ℂ) ^ b[i].val)
      (∏ₐ[i] * A[i, j] * B[↑j])
      (sign_star_eq_self game i)
      (sos_product_core_conjTranspose_eq_self n strat i j)
  simpa [T₁, T₂, T₃] using
    three_selfAdjoint_squares_mulVec_eq_zero T₁ T₂ T₃ Ω hT₁ hT₂ hT₃ hsum

end Stage2

section Stage3
/-!
### Stage 3: Individual SOS-Term Annihilation ⇒ Local Matrix Identities

The sum-of-squares decomposition produces three relation terms.  Once a
positivity argument shows that each term annihilates the EPR vector, the lemmas
in this section remove $\Omega$ and produce the local matrix identities needed
for the solution-group representation.
-/

/-- If the consistency SOS relation annihilates EPR, the local Alice and Bob matrices agree
up to transpose:
$$
  A_{ij} = B_j^T.
$$
-/
lemma consistency_of_epr_annihilates
    (i : Fin G.r) (j : G.V i)
    (A B : Matrix n n ℂ)
    (hCons :
      sosConsistencyTerm n strat i j *ᵥ Ω = 0)
    (hAlice : A[i, j] = bipartiteAliceLift A)
    (hBob : B[↑j] = bipartiteBobLift B)
    (hBobs : IsObservable B) :
    A = Bᵀ := by
  have hCons' :
      (1 - A ⊗ₖ B) *ᵥ Ω = 0 := by
    simpa [hAlice, hBob, sosConsistencyTerm, bipartiteBobLift_mul_bipartiteAliceLift] using hCons
  have hAB : A * Bᵀ = 1 :=
    (one_sub_kronecker_mulVec_epr_eq_zero_iff n A B).mp hCons'
  have hBT : Bᵀ * Bᵀ = 1 := by
    rw [← Matrix.transpose_mul, hBobs.involutive, Matrix.transpose_one]
  calc
    A = A * 1 := (Matrix.mul_one A).symm
    _ = A * (Bᵀ * Bᵀ) := by rw [hBT]
    _ = (A * Bᵀ) * Bᵀ := by rw [Matrix.mul_assoc]
    _ = Bᵀ := by rw [hAB, Matrix.one_mul]

/-- If the row SOS relation annihilates EPR, the corresponding local row product satisfies
the LCS row equation:
$$
  R_i = (-1)^{b_i} I.
$$
-/
lemma row_relation_of_epr_annihilates
    (i : Fin G.r)
    (Row : Matrix n n ℂ)
    (hRow :
      sosRowTerm game n strat i *ᵥ Ω = 0)
    (hRowLift : ∏ₐ[i] = bipartiteAliceLift Row) :
    Row = (-1 : ℂ) ^ b[i].val • 1 := by
  let c : ℂ := (-1 : ℂ) ^ b[i].val
  have hLocal : 1 - c • Row = 0 := by
    have hRow' :
        (1 - c • bipartiteAliceLift Row) *ᵥ Ω = 0 := by
      simpa [c, hRowLift, sosRowTerm] using hRow
    exact (bipartiteAliceLift_one_sub_smul_mulVec_epr_eq_zero_iff n c Row).mp hRow'
  have hcRow : c • Row = 1 := (sub_eq_zero.mp hLocal).symm
  have hc : c * c = 1 := by
    simpa [c] using sign_sq (game.b i)
  calc
    Row = (1 : ℂ) • Row := (one_smul ℂ Row).symm
    _ = (c * c) • Row := by rw [hc]
    _ = c • (c • Row) := by rw [smul_smul]
    _ = c • (1 : Matrix n n ℂ) := by rw [hcRow]

/-- If the third SOS relation annihilates EPR, the corresponding local product identity holds:
$$
  (-1)^{b_i} R_i A_{ij} B_j^T = I.
$$
-/
lemma product_relation_of_epr_annihilates
    (i : Fin G.r) (j : G.V i)
    (A B Row : Matrix n n ℂ)
    (hProd :
      sosProductTerm game n strat i j *ᵥ Ω = 0)
    (hAlice : A[i, j] = bipartiteAliceLift A)
    (hBob : B[↑j] = bipartiteBobLift B)
    (hRowLift : ∏ₐ[i] = bipartiteAliceLift Row) :
    (-1 : ℂ) ^ b[i].val • (Row * A * Bᵀ) = 1 := by
  let c : ℂ := (-1 : ℂ) ^ b[i].val
  have hProd' :
      (1 - c • ((Row * A) ⊗ₖ B)) *ᵥ Ω = 0 := by
    simpa [c, hAlice, hBob, hRowLift, sosProductTerm, bipartiteAliceLift_mul,
      bipartiteAliceLift_mul_bipartiteBobLift, Matrix.mul_assoc] using hProd
  have hLocal :
      c • ((Row * A) * Bᵀ) = 1 :=
    (one_sub_smul_kronecker_mulVec_epr_eq_zero_iff n c (Row * A) B).mp hProd'
  simpa [Matrix.mul_assoc] using hLocal

/-- Bundled extraction of the local matrix identities from the individual SOS relation terms
annihilating EPR.

Given annihilation of the consistency, row, and product SOS terms, this returns
the three local identities
$$
  A_{ij} = B_j^T,\qquad
  R_i = (-1)^{b_i} I,\qquad
  (-1)^{b_i} R_i A_{ij} B_j^T = I.
$$
-/
lemma local_matrix_identities_of_sos_terms_annihilate_epr
    (i : Fin G.r) (j : G.V i)
    (A B Row : Matrix n n ℂ)
    (hCons :
      sosConsistencyTerm n strat i j *ᵥ Ω = 0)
    (hRow :
      sosRowTerm game n strat i *ᵥ Ω = 0)
    (hProd :
      sosProductTerm game n strat i j *ᵥ Ω = 0)
    (hAlice : A[i, j] = bipartiteAliceLift A)
    (hBob : B[↑j] = bipartiteBobLift B)
    (hRowLift : ∏ₐ[i] = bipartiteAliceLift Row)
    (hBobs : IsObservable B) :
    A = Bᵀ ∧
      Row = (-1 : ℂ) ^ (game.b i).val • 1 ∧
      (-1 : ℂ) ^ (game.b i).val • (Row * A * Bᵀ) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · exact consistency_of_epr_annihilates n strat i j A B hCons hAlice hBob hBobs
  · exact row_relation_of_epr_annihilates game n strat i Row hRow hRowLift
  · exact product_relation_of_epr_annihilates game n strat i j A B Row hProd hAlice hBob hRowLift

end Stage3

/-- Final bundled extraction from local-loss annihilation on EPR to the local matrix
identities.

This packages the three stages:
1. local loss annihilates `Ω`, so the scaled SOS square-sum annihilates `Ω`;
2. the positivity argument extracts annihilation of each SOS relation term;
3. EPR injectivity converts those annihilations into local matrix identities.
-/
lemma local_matrix_identities_of_local_loss_annihilate_epr
    (i : Fin G.r) (j : G.V i)
    (A B Row : Matrix n n ℂ)
    (hLoss :
      localLossOperator game strat i j *ᵥ Ω = 0)
    (hAlice : A[i, j] = bipartiteAliceLift A)
    (hBob : B[↑j] = bipartiteBobLift B)
    (hRowLift : ∏ₐ[i] = bipartiteAliceLift Row)
    (hBobs : IsObservable B) :
    A = Bᵀ ∧
      Row = (-1 : ℂ) ^ (game.b i).val • 1 ∧
      (-1 : ℂ) ^ (game.b i).val • (Row * A * Bᵀ) = 1 := by
  have hSos :
      ((1 / 8 : ℂ) • sosSquareSum game n strat i j) *ᵥ Ω = 0 :=
    local_loss_kills_epr_sos_sum game n strat i j hLoss
  rcases sos_sum_kills_epr_implies_terms_kill_epr game n strat i j hSos with
    ⟨hCons, hRow, hProd⟩
  exact local_matrix_identities_of_sos_terms_annihilate_epr
    game n strat i j A B Row hCons hRow hProd hAlice hBob hRowLift hBobs

end LCSSOSTerms

end MIPRE.LCS

end

/- MIPRE.LCS.MagicSquare.Strategy -/
/-
Copyright (c) 2026 Sean Perazzolo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sean Perazzolo
-/





section

/-!
# Mermin-Peres Magic Square Game Strategy

This module defines the layout for the Mermin-Peres magic square Linear Constraint System (LCS) game
and provides a valid quantum strategy for it using observables.

It verifies the commutativity requirements
(both local within equations and global bipartite commutativity)
necessary to define a valid `ObservableStrategy`.
-/

namespace MIPRE.LCS.MagicSquare

section Layout
/-! ## Layout
This section defines the layout/geometry of the Mermin-Peres magic square game.
  -/
/-- The layout of the Mermin-Peres magic square game.
It consists of 6 equations (3 rows and 3 columns) over 9 variables (the cells of the 3x3 grid). -/
def layout : Layout  := {
  r := 6
  s := 9
  V := fun i ↦
  match i with
  | 0 => {0, 1, 2}
  | 1 => {3, 4, 5}
  | 2 => {6, 7, 8}
  | 3 => {0, 3, 6}
  | 4 => {1, 4, 7}
  | 5 => {2, 5, 8}
  }

end Layout

/-- The support-style magic square game, with the final column equation having odd parity. -/
def game : Game layout := {
  b := fun i ↦ if i = ⟨5, by decide⟩ then 1 else 0
}

open Matrix
open scoped Kronecker
open Pauli

section Grid
/-! ## Grid
This section defines a strategy for the game from the previous section,
given as a grid of observables.
-/

/-- The 9 observables for the Mermin-Peres magic square, defined as Kronecker products of
Pauli matrices (X, Y, Z) and the identity (I). -/
def grid : Fin 9 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
  | 0 => X  ⊗ₖ I
  | 1 => I ⊗ₖ X
  | 2 => X  ⊗ₖ X
  | 3 => I ⊗ₖ Y
  | 4 => Y  ⊗ₖ I
  | 5 => Y  ⊗ₖ Y
  | 6 => X  ⊗ₖ Y
  | 7 => Y  ⊗ₖ X
  | 8 => Z  ⊗ₖ Z

/-- Each observable in the Mermin-Peres grid is a self-adjoint involution. -/
lemma isObservable_grid (j : Fin 9) : IsObservable (grid j) := by
  fin_cases j <;>
    dsimp [grid] <;>
    repeat
      first
      | apply IsObservable.kronecker
      | exact isObservable_I
      | exact isObservable_X
      | exact isObservable_Y
      | exact isObservable_Z

end Grid

section Commutativity
/-!
## Commutativity
This section proves the commutativity properties of the magic square grid.

These properties are required for the strategy to be valid.
-/

/-- Helper lemmas establishing pairwise commutativity for each row and column. -/
lemma row1_comm :
    Pairwise
      (fun j k : layout.V (0 : Fin 6) ↦
        Commute (grid j.1) (grid k.1)) := by
  intro j k hjk
  rcases j with ⟨j, hj⟩
  rcases k with ⟨k, hk⟩
  fin_cases j <;> fin_cases k <;> simp +decide [layout] at hj hk hjk ⊢
  <;> dsimp [grid]
  <;> first
    | (apply commute_kronecker_of_commute; all_goals {
        first
        | exact Commute.refl _
        | { rw [I_eq_one]; exact Commute.one_left _ }
        | { rw [I_eq_one]; exact Commute.one_right _ }
      })
    | (apply commute_kronecker_of_anticomm; all_goals {
        first
        | exact X_anticomm_Y
        | exact X_anticomm_Z
        | exact Y_anticomm_Z
        | { rw [X_anticomm_Y]; simp }
        | { rw [Z_mul_X, X_mul_Z]; simp }
        | { rw [Z_mul_Y, Y_mul_Z]; simp }
      })

lemma row2_comm :
    Pairwise
      (fun j k : layout.V (1 : Fin 6) ↦
        Commute (grid j.1) (grid k.1)) := by
  intro j k hjk
  rcases j with ⟨j, hj⟩
  rcases k with ⟨k, hk⟩
  fin_cases j <;> fin_cases k <;> simp +decide [layout] at hj hk hjk ⊢
  <;> dsimp [grid]
  <;> first
    | (apply commute_kronecker_of_commute; all_goals {
        first
        | exact Commute.refl _
        | { rw [I_eq_one]; exact Commute.one_left _ }
        | { rw [I_eq_one]; exact Commute.one_right _ }
      })
    | (apply commute_kronecker_of_anticomm; all_goals {
        first
        | exact X_anticomm_Y
        | exact X_anticomm_Z
        | exact Y_anticomm_Z
        | { rw [X_anticomm_Y]; simp }
        | { rw [Z_mul_X, X_mul_Z]; simp }
        | { rw [Z_mul_Y, Y_mul_Z]; simp }
      })

lemma row3_comm :
    Pairwise
      (fun j k : layout.V (2 : Fin 6) ↦
        Commute (grid j.1) (grid k.1)) := by
  intro j k hjk
  rcases j with ⟨j, hj⟩
  rcases k with ⟨k, hk⟩
  fin_cases j <;> fin_cases k <;> simp +decide [layout] at hj hk hjk ⊢
  <;> dsimp [grid]
  <;> first
    | (apply commute_kronecker_of_commute; all_goals {
        first
        | exact Commute.refl _
        | { rw [I_eq_one]; exact Commute.one_left _ }
        | { rw [I_eq_one]; exact Commute.one_right _ }
      })
    | (apply commute_kronecker_of_anticomm; all_goals {
        first
        | exact X_anticomm_Y
        | exact X_anticomm_Z
        | exact Y_anticomm_Z
        | { rw [X_anticomm_Y]; simp }
        | { rw [Z_mul_X, X_mul_Z]; simp }
        | { rw [Z_mul_Y, Y_mul_Z]; simp }
      })

lemma col1_comm :
    Pairwise
      (fun j k : layout.V (3 : Fin 6) ↦
        Commute (grid j.1) (grid k.1)) := by
  intro j k hjk
  rcases j with ⟨j, hj⟩
  rcases k with ⟨k, hk⟩
  fin_cases j <;> fin_cases k <;> simp +decide [layout] at hj hk hjk ⊢
  <;> dsimp [grid]
  <;> first
    | (apply commute_kronecker_of_commute; all_goals {
        first
        | exact Commute.refl _
        | { rw [I_eq_one]; exact Commute.one_left _ }
        | { rw [I_eq_one]; exact Commute.one_right _ }
      })
    | (apply commute_kronecker_of_anticomm; all_goals {
        first
        | exact X_anticomm_Y
        | exact X_anticomm_Z
        | exact Y_anticomm_Z
        | { rw [X_anticomm_Y]; simp }
        | { rw [Z_mul_X, X_mul_Z]; simp }
        | { rw [Z_mul_Y, Y_mul_Z]; simp }
      })

lemma col2_comm :
    Pairwise
      (fun j k : layout.V (4 : Fin 6) ↦
        Commute (grid j.1) (grid k.1)) := by
  intro j k hjk
  rcases j with ⟨j, hj⟩
  rcases k with ⟨k, hk⟩
  fin_cases j <;> fin_cases k <;> simp +decide [layout] at hj hk hjk ⊢
  <;> dsimp [grid]
  <;> first
    | (apply commute_kronecker_of_commute; all_goals {
        first
        | exact Commute.refl _
        | { rw [I_eq_one]; exact Commute.one_left _ }
        | { rw [I_eq_one]; exact Commute.one_right _ }
      })
    | (apply commute_kronecker_of_anticomm; all_goals {
        first
        | exact X_anticomm_Y
        | exact X_anticomm_Z
        | exact Y_anticomm_Z
        | { rw [X_anticomm_Y]; simp }
        | { rw [Z_mul_X, X_mul_Z]; simp }
        | { rw [Z_mul_Y, Y_mul_Z]; simp }
      })

lemma col3_comm :
    Pairwise
      (fun j k : layout.V (5 : Fin 6) ↦
        Commute (grid j.1) (grid k.1)) := by
  intro j k hjk
  rcases j with ⟨j, hj⟩
  rcases k with ⟨k, hk⟩
  fin_cases j <;> fin_cases k <;> simp +decide [layout] at hj hk hjk ⊢
  <;> dsimp [grid]
  <;> first
    | (apply commute_kronecker_of_commute; all_goals {
        first
        | exact Commute.refl _
        | { rw [I_eq_one]; exact Commute.one_left _ }
        | { rw [I_eq_one]; exact Commute.one_right _ }
      })
    | (apply commute_kronecker_of_anticomm; all_goals {
        first
        | exact X_anticomm_Y
        | exact X_anticomm_Z
        | exact Y_anticomm_Z
        | { rw [X_anticomm_Y]; simp }
        | { rw [Z_mul_X, X_mul_Z]; simp }
        | { rw [Z_mul_Y, Y_mul_Z]; simp }
      })

/-- For every equation of the layout, the associated grid observables commute pairwise. -/
lemma grid_sameEquation_comm (i : Fin 6) :
    Pairwise
      (fun j k : layout.V i ↦
        Commute (grid j.1) (grid k.1)) := by
  fin_cases i
  · exact row1_comm
  · exact row2_comm
  · exact row3_comm
  · exact col1_comm
  · exact col2_comm
  · exact col3_comm

end Commutativity

section Strategy
/-!
## Strategy
This section shows that the grid strategy is a valid strategy for the magic square game.
-/


/-- The Mermin-Peres strategy for the magic square game.
This strategy uses `BipartiteObservableStrategy` to lift the 9 `grid` observables to a
valid bipartite observable strategy on a 16x16 space. It relies on
`grid_sameEquation_comm` to satisfy the commutativity constraints for each equation. -/
noncomputable def merminPeresStrategy :
    BipartiteObservableStrategy (Fin 2 × Fin 2) layout where
  obs := grid
  isObservable := isObservable_grid
  sameEquation_comm := grid_sameEquation_comm

end Strategy

end MIPRE.LCS.MagicSquare

end


