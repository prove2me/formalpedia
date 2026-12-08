-- Prove2me | Definitions.hex_f2.hex_db.Def_Prove2MeRainbowStarGirth
-- name    : Prove2MeRainbowStarGirth
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T04:53:37.338202+00:00
-- url     : https://prove2.me/theorems/f2db8e20-236e-521d-8f6d-ff24eadb8709
-- title:
--   Erdős–Galvin–Hajnal rainbow stars have sharp girth four — definitions
-- statement:
--   A rainbow-star labeling forces one vertex in every vertex coloring to have a same-color neighbor on each label. The cycle predicate disallows a simple cycle with the specified length. Labels on unordered nonedges are immaterial.
-- source:
--   Erdős, Galvin and Hajnal, On set systems having large chromatic number and not containing prescribed subsystems (1975), Definition 6.3 and Problem 7, p. 466, https://users.renyi.hu/~p_erdos/1975-24.pdf#page=42

import Mathlib

namespace Prove2MeRainbowStarGirth

def RainbowStar {V L C : Type} (G : SimpleGraph V) (label : Sym2 V → L) : Prop :=
  ∀ color : V → C, ∃ v, ∀ i : L,
    ∃ w, G.Adj v w ∧ color w = color v ∧ label s(v, w) = i

def NoCycle {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ v (p : G.Walk v v), p.IsCycle → p.length ≠ k

end Prove2MeRainbowStarGirth


