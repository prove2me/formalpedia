-- Prove2me | Definitions.hex_10.hex_9a.Def_MixedPB_MESStyleSupportOrder
-- name    : MixedPB_MESStyleSupportOrder
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-19T13:12:08.758521+00:00
-- url     : https://prove2.me/theorems/109afc60-69fb-54af-a049-3e600f23ec6f
-- title:
--   MES-Style payments with support-ordered processing
-- statement:
--   **MES-Style pre-allocation with projects processed by decreasing support.**
--
--   Let $P_0$ be the pre-selected projects and $B_{\mathrm{MES}}$ the MES budget. As in Method 2 (MES-Style), every voter starts with a budget of $B_{\mathrm{MES}}/n$, and the projects of $P_0$ are funded one at a time as if MES were selecting them.
--
--   - If a project's supporters can afford it, they pay with equal payments capped by their remaining budgets, at the least MES rate.
--   - Otherwise each supporter spends all of their remaining budget, and the unfunded remainder of the cost is discarded.
--
--   This definition fixes the processing order: at every step the next project must have the largest number of supporters among the projects of $P_0$ not yet processed, with ties broken arbitrarily. This is the order used in the source's experiments ("we order $P_0$ by the number of supporters").
--
--   The run relation `MESStyleSupportRun` records such sequential processing. `IsMESStyleSupportOrderPayment I B_MES P₀ π` states that some support-ordered run processes all of $P_0$ and charges voter $i$ the total payment $\pi_i$. Every such payment vector is in particular a MES-Style payment in the sense of Method 2.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 3, Method 2 (MES-Style), footnote and Section 6 (experiments order P0 by the number of supporters).

import Definitions.hex_a0.hex_8e.Def_MixedPB_NullMESStyle

set_option autoImplicit false

noncomputable section

namespace MixedPB

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

/-- MES-Style pre-allocation processing `P₀` in order of decreasing support (ties broken
arbitrarily), the order used in the source's experiments (Section 6). -/
inductive MESStyleSupportRun (I : Instance n P) (P₀ : Finset P) :
    MESStyleState n P → MESStyleState n P → Prop
  | refl (s : MESStyleState n P) : MESStyleSupportRun I P₀ s s
  | step (s t u : MESStyleState n P) (p : P)
      (hp : p ∈ P₀)
      (hmax : ∀ q ∈ P₀, q ∉ s.processed → (supporters I q).card ≤ (supporters I p).card)
      (h : MESStyleStep I p s t) (hrest : MESStyleSupportRun I P₀ t u) :
      MESStyleSupportRun I P₀ s u

/-- MES-Style payments when `P₀` is processed by decreasing number of supporters. -/
def IsMESStyleSupportOrderPayment (I : Instance n P) (B_MES : ℝ) (P₀ : Finset P)
    (π : Fin n → ℝ) : Prop :=
  ∃ s, MESStyleSupportRun I P₀ (mesStyleStart B_MES) s ∧ s.processed = P₀ ∧ s.paid = π

end MixedPB


