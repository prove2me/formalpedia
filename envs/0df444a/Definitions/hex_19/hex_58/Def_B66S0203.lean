-- Prove2me | Definitions.hex_19.hex_58.Def_B66S0203
-- name    : B66S0203
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:37:17.41464+00:00
-- url     : https://prove2.me/theorems/1958d44a-589a-5b08-bcd4-fd86e07f1937
-- title:
--   Bipartite fractional payment constraints
-- statement:
--   A feasible payment is nonnegative, covers every edge to threshold e, and totals at least d on each shore.
-- source:
--   Formalized research result, inventory entry S02-03.

import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
namespace BipartiteTopUp
def neighbors {h n : ℕ} (G : Fin h → Finset (Fin n)) (A : Finset (Fin h)) := A.biUnion G
noncomputable def expansion {h n : ℕ} (G : Fin h → Finset (Fin n)) (A : Finset (Fin h)) : ℝ := (neighbors G A).card/(A.card:ℝ)
def feasible {h n : ℕ} (G : Fin h → Finset (Fin n)) (e d T : ℝ) :=
  ∃ (x : Fin h → ℝ) (y : Fin n → ℝ), (∀ i, 0≤x i) ∧ (∀ j, 0≤y j) ∧
    (∀ i, ∀ j∈G i,e≤x i+y j) ∧ d≤∑ i,x i ∧ d≤∑ j,y j ∧ (∑ i,x i)+(∑ j,y j)=T
end BipartiteTopUp


