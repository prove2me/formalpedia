-- Prove2me | Definitions.hex_cf.hex_59.Def_Prove2MeCircularUpperHalfAllDegrees
-- name    : Prove2MeCircularUpperHalfAllDegrees
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:15:08.001412+00:00
-- url     : https://prove2.me/theorems/cf592cc5-8896-5397-8359-3bdc04f82cba
-- title:
--   Upper-half circular chromatic index in every maximum degree from eight — definitions
-- statement:
--   The circular index is the infimum over radii r≥1 with all edge colors in [0,r) and incident distinct colors at absolute distance between 1 and r−1. Maximum degree is counted in the actual graph and attained at a vertex. Upper-half means the index is strictly between maximum degree plus one half and maximum degree plus one.
-- source:
--   Mazák and Zrubák, Section 8, degree-gap question, https://arxiv.org/html/2603.08822v1#S8

import Mathlib

namespace Prove2MeCircularUpperHalfAllDegrees

def Colorable {V : Type*} (G : SimpleGraph V) (r : ℝ) : Prop :=
  1 ≤ r ∧ ∃ c : G.edgeSet → ℝ, (∀ e, c e ∈ Set.Ico 0 r) ∧
    ∀ e f : G.edgeSet, e ≠ f → (∃ v : V, v ∈ e.val ∧ v ∈ f.val) →
      1 ≤ |c e-c f| ∧ |c e-c f| ≤ r-1

noncomputable def circleIndex {V : Type*} (G : SimpleGraph V) : ℝ :=
  sInf {r | Colorable G r}

def MaximumDegree {V : Type*} (G : SimpleGraph V) (d : ℕ) : Prop :=
  (∀ v, Set.ncard (G.neighborSet v) ≤ d) ∧ ∃ v, Set.ncard (G.neighborSet v)=d

def ExistsWithIndex (n d : ℕ) (r : ℝ) : Prop :=
  ∃ G : SimpleGraph (Fin n), MaximumDegree G d ∧ circleIndex G=r

def UpperHalf (d : ℕ) : Prop :=
  ∃ n : ℕ, ∃ G : SimpleGraph (Fin n), MaximumDegree G d ∧
    (d : ℝ)+1/2 < circleIndex G ∧ circleIndex G < (d : ℝ)+1

end Prove2MeCircularUpperHalfAllDegrees


