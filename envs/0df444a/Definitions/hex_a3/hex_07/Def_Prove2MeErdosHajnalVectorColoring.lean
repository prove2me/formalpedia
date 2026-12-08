-- Prove2me | Definitions.hex_a3.hex_07.Def_Prove2MeErdosHajnalVectorColoring
-- name    : Prove2MeErdosHajnalVectorColoring
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:32:02.517506+00:00
-- url     : https://prove2.me/theorems/a307db77-c525-5f82-b1be-c2a35fd75e20
-- title:
--   Countable coloring from bounded finite vector chromatic number — definitions
-- statement:
--   A vector t-coloring assigns Euclidean unit vectors and bounds the scalar product on every edge by −1/(t−1). The Hall ratio condition uses an independent subset of every nonempty finite vertex set of relative size at least 1/a.
-- source:
--   Erdős–Hajnal–Szemerédi, independence-ratio problem and the vector-coloring strengthening, https://users.renyi.hu/~p_erdos/1982-11.pdf

import Mathlib

namespace Prove2MeErdosHajnalVectorColoring

def VectorColor {V : Type*} (G : SimpleGraph V) (t : ℝ) : Prop :=
  ∃ d : ℕ, ∃ z : V → Fin d → ℝ,
    (∀ v, (∑ i, (z v i)^2)=1) ∧ ∀ u v, G.Adj u v →
      (∑ i, z u i*z v i) ≤ -1/(t-1)

def HallBound {V : Type*} (G : SimpleGraph V) (a : ℝ) : Prop :=
  ∀ S : Finset V, S.Nonempty → ∃ T : Finset V, T ⊆ S ∧
    (∀ u ∈ T, ∀ v ∈ T, ¬ G.Adj u v) ∧ (S.card : ℝ) ≤ a*T.card

end Prove2MeErdosHajnalVectorColoring


