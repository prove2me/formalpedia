-- Prove2me | Definitions.hex_6d.hex_8e.Def_MixedPB_Prop8Data
-- name    : MixedPB_Prop8Data
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T08:37:34.580698+00:00
-- url     : https://prove2.me/theorems/6d8e098a-f232-5e8e-a702-e0297a4ccbb3
-- title:
--   Instance data for Proposition 8
-- statement:
--   Instance data for Proposition 8 of Baychkov–Brill–Utke, *Mixed Voting Rules for Participatory Budgeting* (arXiv:2606.23320v2, PDF p. 30), with voters $0,\dots,99$ (the paper's voter $v$ is voter $v-1$ here) and budget $100$:
--
--   1. $\mathrm{large}$ ($p$ in the paper): cost $48.6$, supporters $\{89,\dots,99\}$;
--   2. $\mathrm{singleton}_j$, $0\le j<10$ ($p_{j+1}$): cost $0.14$, supporter $\{j\}$;
--   3. $\mathrm{shared}$ ($p'$): cost $2.85$, supporters $\{0,\dots,9\}$;
--   4. $\mathrm{missed}_j$, $0\le j<3$ ($p''_{j+1}$): cost $1.5$, supporters $\{0,\dots,8\}$;
--   5. $\mathrm{block}_j$, $0\le j<19$ ($\hat p_{j+1}$): cost $2.31$, supporters $\{4j+10,\dots,4j+13\}$;
--   6. $\mathrm{block}_{19}$ ($\hat p_{20}$): cost $1.88$, supporters $\{9,86,87,88\}$.
--
--   The Greedy outcome is $\{\mathrm{large}\}\cup\{\mathrm{singleton}_j\}$ and the MES outcome adds $\mathrm{shared}$ and all blocks.
--
--   **Formalization Note** The declarations are copied verbatim from the inline declarations of `MixedPB.proposition_8_equal_split_violation_after_greedy`, so that the statement can be posed without inline declarations.
-- source:
--   arXiv:2606.23320v2, Proposition 8, PDF p. 30

import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

noncomputable section

namespace MixedPB

attribute [local instance] Classical.propDecidable

inductive Prop8Project
  | large
  | singleton : Fin 10 → Prop8Project
  | shared
  | missed : Fin 3 → Prop8Project
  | block : Fin 20 → Prop8Project
  deriving DecidableEq, Fintype

def prop8Cost : Prop8Project → ℝ
  | .large => 243 / 5
  | .singleton _ => 7 / 50
  | .shared => 57 / 20
  | .missed _ => 3 / 2
  | .block j => if j.val < 19 then 231 / 100 else 47 / 25

def prop8Approvals (i : Fin 100) : Finset Prop8Project :=
  Finset.univ.filter fun p => match p with
    | .large => 89 ≤ i.val
    | .singleton j => i.val = j.val
    | .shared => i.val < 10
    | .missed _ => i.val < 9
    | .block j => if j.val < 19 then
        4 * j.val + 10 ≤ i.val ∧ i.val ≤ 4 * j.val + 13
      else i.val = 9 ∨ i.val = 86 ∨ i.val = 87 ∨ i.val = 88

def prop8GreedyOut : Finset Prop8Project :=
  Finset.univ.filter fun p => match p with | .large | .singleton _ => True | _ => False

def prop8MESOut : Finset Prop8Project :=
  Finset.univ.filter fun p => match p with
    | .large | .singleton _ | .shared | .block _ => True
    | .missed _ => False

end MixedPB


