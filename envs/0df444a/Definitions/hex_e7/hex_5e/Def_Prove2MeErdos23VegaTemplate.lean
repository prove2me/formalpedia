-- Prove2me | Definitions.hex_e7.hex_5e.Def_Prove2MeErdos23VegaTemplate
-- name    : Prove2MeErdos23VegaTemplate
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:26:16.147153+00:00
-- url     : https://prove2.me/theorems/e75e32a4-ad97-58d6-9c57-511f218bea84
-- title:
--   The weighted Erdős bipartization bound for Vega-template preimages — definitions
-- statement:
--   There are three core colors in cyclic order, six crown labels, and two apex labels. Within the core the cyclic orientation has strictly increasing integer ranks. The other possible edges are exactly the crown, its equal-color attachments, the two apex-to-crown stars, and the apex edge. Labels may repeat and admissible edges may be missing. Divide the ordered pair sum by two to count unordered edge mass.
-- source:
--   Erdős Problem 23, Vega template and the ordered-core generalization, https://www.erdosproblems.com/23

import Mathlib

namespace Prove2MeErdos23VegaTemplate

inductive Label where
  | core (color : Fin 3)
  | a (color : Fin 3)
  | b (color : Fin 3)
  | x
  | y

def Forward (u v : Label) (ru rv : ℕ) : Prop :=
  match u,v with
  | .core i,.core j => j=i+1 ∧ ru < rv
  | .a i,.b j => i ≠ j
  | .a i,.core j => i=j
  | .b i,.core j => i=j
  | .x,.a _ => True
  | .y,.b _ => True
  | .x,.y => True
  | _,_ => False

def OrderedCrown {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ label : V → Label, ∃ rank : V → ℕ, ∀ u v,
    G.Adj u v → Forward (label u) (label v) (rank u) (rank v) ∨
      Forward (label v) (label u) (rank v) (rank u)

noncomputable def badMass {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → ℝ) (c : V → Bool) : ℝ := by
  classical
  exact (∑ u, ∑ v, if G.Adj u v ∧ c u=c v then w u*w v else 0)/2

end Prove2MeErdos23VegaTemplate


