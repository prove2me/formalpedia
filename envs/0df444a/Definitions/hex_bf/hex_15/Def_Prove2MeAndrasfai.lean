-- Prove2me | Definitions.hex_bf.hex_15.Def_Prove2MeAndrasfai
-- name    : Prove2MeAndrasfai
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-01T21:27:11.658033+00:00
-- url     : https://prove2.me/theorems/bf154a33-1fee-50fc-acf0-c441d8decddd
-- title:
--   Heinig’s sharp weighted Andrásfai bipartification bound — definitions
-- statement:
--   The rank-k template joins cyclic residues whose clockwise difference is between k and 2k−1 inclusive. The monochromatic weight sums vertex-weight products over monochromatic edges, counting each unordered edge once.
-- source:
--   Peter Christian Heinig, The Erdős bipartification conjecture is true in the special case of Andrásfai graphs, Conjecture 6, p. 7 (2009), https://arxiv.org/pdf/0907.3928#page=7

import Mathlib

namespace Prove2MeAndrasfai

def templateAdj (k : ℕ) (a b : Fin (3*k-1)) : Prop :=
  let d := (b.val + (3*k-1) - a.val) % (3*k-1)
  k ≤ d ∧ d ≤ 2*k-1

noncomputable def monochromaticWeight {V : Type} [Fintype V] (G : SimpleGraph V)
    (w : V → ℝ) (color : V → Bool) : ℝ := by
  classical
  exact (∑ u, ∑ v, if G.Adj u v ∧ color u = color v then w u * w v else 0) / 2

end Prove2MeAndrasfai


