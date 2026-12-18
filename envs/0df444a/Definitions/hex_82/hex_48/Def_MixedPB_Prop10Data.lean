-- Prove2me | Definitions.hex_82.hex_48.Def_MixedPB_Prop10Data
-- name    : MixedPB_Prop10Data
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T08:21:13.892862+00:00
-- url     : https://prove2.me/theorems/8248ccae-4c2f-550e-a0b1-9a89e7fb5aeb
-- title:
--   Fixed-data class for Proposition 10
-- statement:
--   Auxiliary data for Proposition 10 of Baychkov–Brill–Utke, *Mixed Voting Rules for Participatory Budgeting* (arXiv:2606.23320v2, PDF pp. 33–34).
--
--   1. A **fixed-data member** for $n$ voters is a finite project carrier $P$ (with decidable equality) together with a PB instance $I$ on $P$ and a distinguished pre-selected project $p\in P$.
--   2. $J$ satisfies the fixed data $(N_p, B, c_p, B_{MES}, v^*)$ when the instance budget is $B$, $c(p)=c_p$, the supporters of $p$ are exactly $N_p$, there is at least one project other than $p$, and $v^*$ is the threshold value of $I$ (cost valuation, budget $B_{MES}$, pre-selected set $\{p\}$).
--   3. The Value-Based payment with fixed data is
--   $$\pi_i = \begin{cases} \dfrac{c_p}{\max(|N_p|, v^*)} & i\in N_p,\\ 0 & \text{otherwise.}\end{cases}$$
--   4. `costGeneral I` is cost satisfaction, the general satisfaction function with $\mu(q)=c(q)$.
--
--   These are the class $\mathcal I$ and the auxiliary objects used in the statement of Proposition 10.
--
--   **Formalization Note** The declarations are copied verbatim from the inline declarations of `MixedPB.proposition_10_value_based_profile_unique`, so that the statement can be posed without inline declarations.
-- source:
--   arXiv:2606.23320v2, Proposition 10, PDF pp. 33-34

import Definitions.hex_c9.hex_60.Def_MixedPB_GeneralSatisfaction
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

noncomputable section

universe u
namespace MixedPB

/-- One member of Proposition 10's class; project carriers may vary between members. -/
structure FixedDataMember (n : ℕ) where
  P : Type u
  fintypeP : Fintype P
  decEqP : DecidableEq P
  I : @Instance n P fintypeP decEqP
  p : P

def IsFixedDataMember {n : ℕ} (N_p : Finset (Fin n))
    (B pCost B_MES vstar : ℝ) (J : FixedDataMember n) : Prop :=
  letI := J.fintypeP
  letI := J.decEqP
  J.I.budget = B ∧ J.I.cost J.p = pCost ∧ supporters J.I J.p = N_p ∧
    (∃ q : J.P, q ≠ J.p) ∧
    IsThresholdValue J.I J.I.cost B_MES {J.p} vstar

def fixedValuePayment {n : ℕ} (N_p : Finset (Fin n))
    (pCost vstar : ℝ) (i : Fin n) : ℝ :=
  if i ∈ N_p then pCost / max (N_p.card : ℝ) vstar else 0

def costGeneral {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) : GeneralSatisfaction I := ⟨I.cost, I.cost_pos⟩

end MixedPB


