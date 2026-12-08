-- Prove2me | Definitions.hex_49.hex_ba.Def_Prove2MeContinuumRainbow
-- name    : Prove2MeContinuumRainbow
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T04:48:40.357144+00:00
-- url     : https://prove2.me/theorems/49ba3e4b-69ad-5b5f-ac89-d42075f5f8dd
-- title:
--   Erdős–Galvin–Hajnal continuum rainbow stars avoiding short odd cycles — definitions
-- statement:
--   A labeled graph has the rainbow-star property if every coloring by a prescribed color type leaves some vertex with same-color neighbors for all labels. A length is forbidden when no simple closed cycle in the graph has that length.
-- source:
--   Erdős, Galvin and Hajnal, On set systems having large chromatic number and not containing prescribed subsystems (1975), Definition 6.3 and Problem 6, p. 462, https://users.renyi.hu/~p_erdos/1975-24.pdf#page=38

import Mathlib

namespace Prove2MeContinuumRainbow

def RainbowStar {V L C : Type} (G : SimpleGraph V) (label : Sym2 V → L) : Prop :=
  ∀ color : V → C, ∃ v, ∀ i : L,
    ∃ w, G.Adj v w ∧ color w = color v ∧ label s(v, w) = i

def NoCycle {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ v (p : G.Walk v v), p.IsCycle → p.length ≠ k

end Prove2MeContinuumRainbow


