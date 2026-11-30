-- Prove2me | Definitions.hex_3c.hex_40.Def_CCT_MassMark
-- name    : CCT_MassMark
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T14:38:14.809266+00:00
-- url     : https://prove2.me/theorems/3c40922e-5274-5598-bc4e-85e51ebca776
-- title:
--   Mass trees and postorder separator marking with threshold $t$
-- statement:
--   A *mass tree* is a rooted tree whose vertices carry natural-number masses $b(v)$. Its total mass is $W=\sum_v b(v)$.
--
--   *Postorder marking* with threshold $t$ processes the vertices bottom-up. At a vertex $v$, the retained mass is $b(v)$ plus the retained masses of its children. If this exceeds $t$, the vertex is marked and its retained mass is reset to $0$; otherwise it keeps that retained mass. The function `mark t` returns the pair (retained mass at the root, number of marks).
--
--   This is the procedure of Section 2.3 that turns the guide tree into probes: "In postorder, mark a vertex if its remaining subtree mass exceeds $t$, and reset its retained mass to zero."
--
--   **Formalization Note.** Trees are a nested inductive type with lists of children. `mass`/`massL` and `mark`/`markL` are defined by mutual structural recursion.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 2.3, paragraph 'Weighted separation and implementation'.

import Mathlib.Order.Basic

set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.MassMark

/-- A rooted tree whose vertices carry natural-number masses. -/
inductive MTree where
  | node (b : ℕ) (children : List MTree)

mutual
/-- Total mass of a tree. -/
def MTree.mass : MTree → ℕ
  | .node b cs => b + MTree.massL cs
/-- Total mass of a list of trees. -/
def MTree.massL : List MTree → ℕ
  | [] => 0
  | c :: cs => c.mass + MTree.massL cs
end

mutual
/-- Postorder marking with threshold `t`: (retained mass at the root, number of marks).
A vertex is marked when its remaining subtree mass exceeds `t`; its retained mass is reset to zero. -/
def MTree.mark (t : ℕ) : MTree → ℕ × ℕ
  | .node b cs =>
    let r := MTree.markL t cs
    if t < b + r.1 then (0, r.2 + 1) else (b + r.1, r.2)
/-- Marking a list of sibling subtrees: (sum of retained masses, total number of marks). -/
def MTree.markL (t : ℕ) : List MTree → ℕ × ℕ
  | [] => (0, 0)
  | c :: cs =>
    let a := c.mark t
    let r := MTree.markL t cs
    (a.1 + r.1, a.2 + r.2)
end

end ChenCapacityTerminals.Exact.MassMark


