-- Prove2me | Definitions.hex_83.hex_31.Def_MixedPB_Instance
-- name    : MixedPB_Instance
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:02:48.94594+00:00
-- url     : https://prove2.me/theorems/833104b3-1c41-52d8-8ed3-d1219a4e7adc
-- title:
--   Approval-based participatory-budgeting instances
-- statement:
--   Finite approval PB instances with a positive budget and costs, at least one voter, and a nonempty supporter set for every project; includes set cost, cost satisfaction, welfare, feasibility, affordability, and exhaustiveness.
-- source:
--   arXiv:2606.23320v2, Section 2 preliminaries, PDF p. 3

import Mathlib

set_option autoImplicit false

noncomputable section

namespace MixedPB

open scoped BigOperators

/-- An approval-based participatory-budgeting instance (Section 2, PDF p. 3).
Voters are `Fin n`; projects form a finite type.  Positivity and the paper's technical
nonempty-support assumption are part of the structure. -/
structure Instance (n : ℕ) (P : Type*) [Fintype P] [DecidableEq P] where
  budget : ℝ
  approvals : Fin n → Finset P
  cost : P → ℝ
  n_pos : 0 < n
  budget_pos : 0 < budget
  cost_pos : ∀ p, 0 < cost p
  support_nonempty : ∀ p, (Finset.univ.filter fun i => p ∈ approvals i).Nonempty

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

/-- `N_p`, the voters approving project `p`. -/
def supporters (I : Instance n P) (p : P) : Finset (Fin n) :=
  Finset.univ.filter fun i => p ∈ I.approvals i

/-- `c(S) = ∑_{p∈S} c(p)`. -/
def costSet (I : Instance n P) (S : Finset P) : ℝ :=
  ∑ p ∈ S, I.cost p

/-- Cost satisfaction `μ_i(S) = c(S ∩ A_i)`. -/
def costSatisfaction (I : Instance n P) (i : Fin n) (S : Finset P) : ℝ :=
  costSet I (S ∩ I.approvals i)

/-- Utilitarian welfare under cost satisfaction. -/
def welfare (I : Instance n P) (S : Finset P) : ℝ :=
  ∑ i, costSatisfaction I i S

def FeasibleAt (I : Instance n P) (B : ℝ) (S : Finset P) : Prop :=
  costSet I S ≤ B

def AffordableAt (I : Instance n P) (B : ℝ) (S : Finset P) (p : P) : Prop :=
  p ∉ S ∧ costSet I S + I.cost p ≤ B

def ExhaustiveAt (I : Instance n P) (B : ℝ) (S : Finset P) : Prop :=
  ∀ p, p ∉ S → B < costSet I S + I.cost p

/-- Projects approved by every member of a voter group. -/
def commonApproved (I : Instance n P) (N' : Finset (Fin n)) : Finset P :=
  Finset.univ.filter fun p => ∀ i ∈ N', p ∈ I.approvals i

end MixedPB


