-- Prove2me | Definitions.hex_0e.hex_11.Def_MixedPB_Prop9Data
-- name    : MixedPB_Prop9Data
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T08:14:52.250693+00:00
-- url     : https://prove2.me/theorems/0e1143b8-415e-5df5-8fb1-3cd46d2aa0a5
-- title:
--   Proposition 9 instance data
-- statement:
--   Instance data for Proposition 9 of Baychkov–Brill–Utke, *Mixed Voting Rules for Participatory Budgeting*, PDF p. 32.
--
--   There are $100$ voters and $102$ projects:
--   - $p_0$ with cost $5000$ and $p_1$ with cost $5100$, both approved by every voter;
--   - singleton projects $s_j$, $j = 1,\dots,100$, each of cost $50$ and approved only by voter $j$.
--
--   The pre-selected set is $P_0 = \{p_0\} \cup \{s_1,\dots,s_{100}\}$.
--
--   **Formalization Note** The declarations are copied verbatim from the inline declarations of `MixedPB.proposition_9_intermediate_ex_post_fail`, so the statement can be posed without inline declarations.
-- source:
--   arXiv:2606.23320v2, Proposition 9, PDF p. 32

import Definitions.hex_26.hex_7b.Def_MixedPB_BudgetIncrease
import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

noncomputable section
namespace MixedPB

attribute [local instance] Classical.propDecidable

inductive Prop9Project
  | p0
  | p1
  | singleton : Fin 100 → Prop9Project
  deriving DecidableEq, Fintype

def prop9Cost : Prop9Project → ℝ
  | .p0 => 5000
  | .p1 => 5100
  | .singleton _ => 50

def prop9Approvals (i : Fin 100) : Finset Prop9Project :=
  Finset.univ.filter fun p => match p with
    | .p0 | .p1 => True
    | .singleton j => i = j

def prop9Preselected : Finset Prop9Project :=
  Finset.univ.filter fun p => match p with | .p0 | .singleton _ => True | .p1 => False

end MixedPB


