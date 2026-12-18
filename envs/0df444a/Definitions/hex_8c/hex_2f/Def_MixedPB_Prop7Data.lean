-- Prove2me | Definitions.hex_8c.hex_2f.Def_MixedPB_Prop7Data
-- name    : MixedPB_Prop7Data
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T09:03:02.218184+00:00
-- url     : https://prove2.me/theorems/8c2f5dcf-6e88-554f-805c-5bcc36ff88f5
-- title:
--   Instance data for Proposition 7
-- statement:
--   Instance data for Proposition 7 of Baychkov–Brill–Utke, *Mixed Voting Rules for Participatory Budgeting* (arXiv:2606.23320v2, PDF pp. 28–29). The data are parametrized by $k\ge1$, with $\lambda=\lceil k/4\rceil$ (computed as $(k+3)/4$ in $\mathbb N$). Voters are $0,\dots,99$; the paper's voter $v$ is voter $v-1$ here.
--
--   1. Type 1: for $j<50$, a project $p_j$ of cost $1$ approved by voter $j$ and by voters $61,\dots,99$ (40 supporters).
--   2. Type 2: for every 10-subset $\bar N\subseteq\{0,\dots,49\}$, $5\lambda$ projects of cost $1/\lambda$ approved exactly by $\bar N$.
--   3. Type 3: for every 40-subset $\hat N\subseteq\{0,\dots,49\}$, $40\lambda$ projects of cost $\tfrac{39}{40\lambda}$ approved exactly by $\hat N$.
--   4. Type 4: one project of cost $11$ approved by voters $50,\dots,60$.
--
--   The pre-selected set is the set of type-1 projects.
--
--   **Formalization Note** The declarations are copied verbatim from the inline declarations of `MixedPB.proposition_7_mes_style_violation_after_greedy`, so that the statement can be posed without inline declarations.
-- source:
--   arXiv:2606.23320v2, Proposition 7, PDF pp. 28-29 (Table 4)

import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_a0.hex_8e.Def_MixedPB_NullMESStyle

set_option autoImplicit false

noncomputable section

namespace MixedPB

attribute [local instance] Classical.propDecidable

def prop7Lambda (k : ℕ) : ℕ := (k + 3) / 4

abbrev TenSet := {S : Finset (Fin 50) // S.card = 10}
abbrev FortySet := {S : Finset (Fin 50) // S.card = 40}

inductive Prop7Project (k : ℕ)
  | type1 : Fin 50 → Prop7Project k
  | type2 : TenSet → Fin (5 * prop7Lambda k) → Prop7Project k
  | type3 : FortySet → Fin (40 * prop7Lambda k) → Prop7Project k
  | type4 : Prop7Project k
  deriving DecidableEq, Fintype

def prop7Cost (k : ℕ) : Prop7Project k → ℝ
  | .type1 _ => 1
  | .type2 _ _ => 1 / (prop7Lambda k : ℝ)
  | .type3 _ _ => 39 / (40 * prop7Lambda k : ℝ)
  | .type4 => 11

def prop7Approvals (k : ℕ) (i : Fin 100) : Finset (Prop7Project k) :=
  Finset.univ.filter fun p => match p with
    | .type1 j => i.val = j.val ∨ 61 ≤ i.val
    | .type2 S _ => ∃ h : i.val < 50, (⟨i.val, h⟩ : Fin 50) ∈ S.1
    | .type3 S _ => ∃ h : i.val < 50, (⟨i.val, h⟩ : Fin 50) ∈ S.1
    | .type4 => 50 ≤ i.val ∧ i.val ≤ 60

def prop7Preselected (k : ℕ) : Finset (Prop7Project k) :=
  Finset.univ.filter fun p => match p with | .type1 _ => True | _ => False

end MixedPB


