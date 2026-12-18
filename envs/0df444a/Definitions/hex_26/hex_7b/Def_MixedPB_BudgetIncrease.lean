-- Prove2me | Definitions.hex_26.hex_7b.Def_MixedPB_BudgetIncrease
-- name    : MixedPB_BudgetIncrease
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:10:24.215256+00:00
-- url     : https://prove2.me/theorems/267beb89-1ca9-590f-b428-9adb67cc5ba0
-- title:
--   Ex-ante, intermediate, and ex-post MES budget increase
-- statement:
--   Appendix D's three variants, with the ex-ante method rerunning the full pre-allocation at the increased share.
-- source:
--   arXiv:2606.23320v2, Appendix D, PDFs 31-32

import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

noncomputable section

namespace MixedPB

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

inductive BudgetIncrease
  | exAnte
  | intermediate
  | exPost
  deriving DecidableEq

def IncreasedShare (I : Instance n P) (α β : ℝ) (x : ℕ) : ℝ :=
  α + (x : ℝ) * β / I.budget

/-- Appendix D's ex-ante variant: rerun the complete pre-allocation at the increased
MES budget, so Value-Based recomputes its threshold. -/
def IsExAnteIncrease (I : Instance n P) (P₀ : Finset P) (α β : ℝ) (x : ℕ)
    (π b : Fin n → ℝ) : Prop :=
  IsPreallocationProfile I P₀ (IncreasedShare I α β x) π b

/-- Intermediate variant: keep the original stage-1 payments, then rebalance the
larger remaining budget. -/
def IsIntermediateIncrease (I : Instance n P) (P₀ : Finset P) (α β : ℝ) (x : ℕ)
    (π b : Fin n → ℝ) : Prop :=
  PaymentFeasible I P₀ π ∧ IsRebalanced I (IncreasedShare I α β x) π b

/-- Ex-post variant: add `xβ/n` to each original rebalanced voter budget. -/
def IsExPostIncrease (I : Instance n P) (P₀ : Finset P) (α β : ℝ) (x : ℕ)
    (π b bx : Fin n → ℝ) : Prop :=
  IsPreallocationProfile I P₀ α π b ∧
    bx = fun i => b i + (x : ℝ) * β / (n : ℝ)

end MixedPB


