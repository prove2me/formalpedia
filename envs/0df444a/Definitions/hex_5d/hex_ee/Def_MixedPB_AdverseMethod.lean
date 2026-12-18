-- Prove2me | Definitions.hex_5d.hex_ee.Def_MixedPB_AdverseMethod
-- name    : MixedPB_AdverseMethod
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T07:38:03.332712+00:00
-- url     : https://prove2.me/theorems/5deeab0c-fcb4-58b8-9479-885f2b9c00c2
-- title:
--   Adverse pre-payment methods (Equal-Split, MES-Style)
-- statement:
--   The two **adverse pre-payment methods** of Theorem 4 in Baychkov–Brill–Utke, *Mixed Voting Rules for Participatory Budgeting*.
--
--   Let $M \in \{\textsf{Equal-Split}, \textsf{MES-Style}\}$, let $I$ be a participatory-budgeting instance with $n$ voters, let $B_{MES}$ be the budget of the MES stage, and let $P_0$ be the set of pre-selected projects. The predicate $\mathrm{UsesAdversePayment}(M, I, B_{MES}, P_0, \pi)$ states that the payment vector $\pi \in \mathbb R^n$ is the one computed by $M$:
--
--   1. if $M = \textsf{Equal-Split}$, then $\pi$ is the Equal-Split payment for $P_0$: each project's cost is split equally among its supporters;
--   2. if $M = \textsf{MES-Style}$, then $\pi$ is an MES-Style payment for $P_0$ with budget $B_{MES}$.
--
--   These are exactly the two methods for which Theorem 4 exhibits violations of $\alpha$-budget EJR up to $k$ projects.
--
--   **Formalization Note** The declarations are copied verbatim from the inline declarations in the formal statement of `MixedPB.theorem_4_equal_split_mes_style_violations`. Publishing them as a module lets Theorem 4 be stated without inline declarations.
-- source:
--   arXiv:2606.23320v2, Theorem 4, PDF p. 12

import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_a0.hex_8e.Def_MixedPB_NullMESStyle

set_option autoImplicit false
namespace MixedPB

/-- The two adverse pre-payment methods of Theorem 4 (PDF p. 12). -/
inductive AdverseMethod
  | equalSplit
  | mesStyle
  deriving DecidableEq

/-- `π` is the pre-payment computed by the adverse method `M`. -/
def UsesAdversePayment {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (M : AdverseMethod) (I : Instance n P) (B_MES : ℝ) (P₀ : Finset P)
    (π : Fin n → ℝ) : Prop :=
  match M with
  | .equalSplit => IsEqualSplitPayment I P₀ π
  | .mesStyle => IsMESStylePayment I B_MES P₀ π

end MixedPB


