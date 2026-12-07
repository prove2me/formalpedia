-- Prove2me | Definitions.hex_7c.hex_38.Def_LawsOfForm_Parentheticals
-- name    : LawsOfForm_Parentheticals
-- status  : Definition
-- author  : @FiniteUniverse
-- created : 2026-12-07T05:56:56.674814+00:00
-- url     : https://prove2.me/theorems/7c387125-9ecc-5437-8fa0-6a8a03b36e40
-- title:
--   Reading a binary tree as a parenthetical
-- statement:
--   Each internal node joins the rendering of its left subtree to the parenthesized rendering of its right subtree. A leaf renders as the empty string.
-- source:
--   L. H. Kauffman, 'Laws of Form: An Exploration in Mathematics and Foundations' (rough draft, 2006): every parenthetical is uniquely X(Y), P = * + P(P), and C_n = (1/(n+1)) C(2n, n). Mathlib's count of binary trees is used.

import Mathlib.Combinatorics.Enumerative.Catalan.Tree

set_option autoImplicit false

namespace LawsOfForm

/-! Parentheticals in their noncommutative mode, after L. H. Kauffman, "Laws of Form: An Exploration in
Mathematics and Foundations" (rough draft, 2006), the section on counting parentheticals. Every parenthetical is
uniquely X(Y) with X and Y smaller parentheticals, possibly empty; so a parenthetical is a binary tree, `nil` the
empty one and `node () X Y` the parenthetical X(Y). -/

/-- The parenthetical a binary tree writes, as a string of opening (`true`) and closing (`false`) parentheses:
the empty string for `nil`, and X(Y) for `node () X Y`. -/
def parenString : BinaryTree Unit → List Bool
  | .nil => []
  | .node _ X Y => parenString X ++ (true :: parenString Y ++ [false])

end LawsOfForm


