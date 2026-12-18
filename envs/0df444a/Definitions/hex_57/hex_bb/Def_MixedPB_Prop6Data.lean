-- Prove2me | Definitions.hex_57.hex_bb.Def_MixedPB_Prop6Data
-- name    : MixedPB_Prop6Data
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T08:27:50.470545+00:00
-- url     : https://prove2.me/theorems/57bbfa99-08de-5c34-811d-82b36bae7097
-- title:
--   Instance data for Proposition 6
-- statement:
--   Instance data for Proposition 6 of Baychkov–Brill–Utke, *Mixed Voting Rules for Participatory Budgeting* (arXiv:2606.23320v2, PDF pp. 27–28), for parameters $l,k\ge 1$, with $n=8l$ voters $0,\dots,8l-1$:
--
--   1. $4l$ projects $\mathrm{pre}_j$ ($0\le j<4l$), each of cost $1$ and approved only by voter $j$;
--   2. $2k$ projects $\mathrm{common}_c$ ($0\le c<2k$), each of cost $\dfrac{8l}{8kl}=\dfrac1k$ and approved by voters $0,\dots,4l-1$;
--   3. one project $\mathrm{big}$ of cost $4l$, approved by voters $4l,\dots,8l-1$.
--
--   The pre-selected set is $\{\mathrm{pre}_j\}_{j<4l}$, and the outcome considered is that set together with $\mathrm{big}$.
--
--   **Formalization Note** The declarations are copied verbatim from the inline declarations of `MixedPB.proposition_6_equal_split_arbitrarily_weak_violation`, so that the statement can be posed without inline declarations.
-- source:
--   arXiv:2606.23320v2, Proposition 6, PDF pp. 27-28 (Table 3)

import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

noncomputable section

namespace MixedPB

attribute [local instance] Classical.propDecidable

inductive Prop6Project (l k : ℕ)
  | pre : Fin (4 * l) → Prop6Project l k
  | common : Fin (2 * k) → Prop6Project l k
  | big : Prop6Project l k
  deriving DecidableEq, Fintype

def prop6Cost (l k : ℕ) : Prop6Project l k → ℝ
  | .pre _ => 1
  | .common _ => (8 * l : ℝ) / (8 * k * l : ℝ)
  | .big => (4 * l : ℝ)

def prop6Approvals (l k : ℕ) (i : Fin (8 * l)) : Finset (Prop6Project l k) :=
  Finset.univ.filter fun p => match p with
    | .pre j => i.val = j.val
    | .common _ => i.val < 4 * l
    | .big => 4 * l ≤ i.val

def prop6Preselected (l k : ℕ) : Finset (Prop6Project l k) :=
  Finset.univ.filter fun p => match p with | .pre _ => True | _ => False

def prop6Outcome (l k : ℕ) : Finset (Prop6Project l k) :=
  insert .big (prop6Preselected l k)

end MixedPB


