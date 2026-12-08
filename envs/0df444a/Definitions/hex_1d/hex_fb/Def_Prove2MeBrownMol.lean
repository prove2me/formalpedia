-- Prove2me | Definitions.hex_1d.hex_fb.Def_Prove2MeBrownMol
-- name    : Prove2MeBrownMol
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:05:30.096484+00:00
-- url     : https://prove2.me/theorems/1dfb7eff-f0f5-53e9-8817-7c1efdfe1233
-- title:
--   Brown–Mol inner annulus counterfamily for subtree roots — definitions
-- statement:
--   Sum one monomial of degree equal to the number of vertices for each subset whose induced graph is connected. Mathlib connectedness requires a nonempty vertex type.
-- source:
--   Brown and Mol, On the roots of the subtree polynomial, Conjecture 4.2, https://arxiv.org/pdf/1810.08655#page=14

import Mathlib

namespace Prove2MeBrownMol

noncomputable def subtreePolynomial {V : Type} [Fintype V] (G : SimpleGraph V) :
    Polynomial ℂ := by
  classical
  let subtrees : Finset (Finset V) := (Finset.univ : Finset V).powerset.filter
    (fun S => S.Nonempty ∧ (G.induce (S : Set V)).Connected)
  exact ∑ S ∈ subtrees, Polynomial.X ^ (Finset.card S)

end Prove2MeBrownMol


