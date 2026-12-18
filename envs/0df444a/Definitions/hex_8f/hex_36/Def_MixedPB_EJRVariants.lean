-- Prove2me | Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants
-- name    : MixedPB_EJRVariants
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:05:43.806202+00:00
-- url     : https://prove2.me/theorems/8f366625-30df-5a5a-96d1-8e550a4ff3f2
-- title:
--   Cohesiveness, EJR, EJR1, and EJRk
-- statement:
--   Definitions 12-15 with nonempty cohesive voter groups.
-- source:
--   arXiv:2606.23320v2, Definitions 12-15, PDF p. 26

import Definitions.hex_83.hex_31.Def_MixedPB_Instance

set_option autoImplicit false

namespace MixedPB

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

inductive EJRVariants
  | ejr
  | ejr1
  | ejrk (k : ℕ)
  deriving DecidableEq

/-- Definition 12, with the nonempty-group reading used throughout the mission. -/
def IsCohesive (I : Instance n P) (α : ℝ) (N' : Finset (Fin n))
    (T : Finset P) : Prop :=
  N'.Nonempty ∧ T ⊆ commonApproved I N' ∧
    costSet I T ≤ α * (N'.card : ℝ) * I.budget / (n : ℝ)

/-- Definition 13. -/
def EJR (I : Instance n P) (α : ℝ) (Pstar : Finset P) : Prop :=
  ∀ N' T, IsCohesive I α N' T →
    T ⊆ Pstar ∨ ∃ i ∈ N', costSet I T ≤ costSatisfaction I i Pstar

/-- Definition 14. -/
def EJR1 (I : Instance n P) (α : ℝ) (Pstar : Finset P) : Prop :=
  ∀ N' T, IsCohesive I α N' T →
    T ⊆ Pstar ∨
      ∃ i ∈ N', ∃ p ∈ I.approvals i \ Pstar,
        costSet I T < costSatisfaction I i Pstar + I.cost p

/-- Definition 15.  The comparison `|T ∩ P*| > |T| - k` is evaluated in `ℤ`, as on the
page (footnote 12): when `|T| < k` the right-hand side is negative and the first
disjunct holds. -/
def EJRk (I : Instance n P) (α : ℝ) (k : ℕ) (Pstar : Finset P) : Prop :=
  ∀ N' T, IsCohesive I α N' T →
    ((T.card : ℤ) - k < ((T ∩ Pstar).card : ℤ)) ∨
      ∃ i ∈ N', ∃ Q : Finset P,
        Q ⊆ I.approvals i \ Pstar ∧ Q.card ≤ k ∧
          costSet I T < costSatisfaction I i Pstar + costSet I Q

end MixedPB


