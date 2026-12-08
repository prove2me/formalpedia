-- Prove2me | Definitions.hex_37.hex_f8.Def_Prove2MeLopezPousoSeguraNodes
-- name    : Prove2MeLopezPousoSeguraNodes
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T06:15:45.406556+00:00
-- url     : https://prove2.me/theorems/37f82a4c-ad4d-573c-9fc3-7bf030069f97
-- title:
--   Exact and eventual violations of the Gauss–Legendre secondary-node bounds — definitions
-- statement:
--   The nodal polynomial is the ordinary Legendre polynomial from Rodrigues’ formula. Its n distinct roots in (−1,1) are strictly increasing. The Gauss weights use its derivative. Intermediate nodes accumulate weights from −1, secondary nodes are adjacent midpoints, and partial moments sum the earlier node-weight products.
-- source:
--   López Pouso and Segura, Uniform relations between the Gauss–Legendre nodes and weights, Conjectures 3 and 7, https://link.springer.com/article/10.1186/s13660-025-03283-w

import Mathlib

namespace Prove2MeLopezPousoSeguraNodes

open Polynomial
open scoped BigOperators

noncomputable def legendre (n : ℕ) : Polynomial ℝ :=
  C (1/((2:ℝ)^n*(n.factorial : ℝ))) * (derivative^[n]) ((X^2-1)^n)

def Nodes {n : ℕ} (x : Fin n → ℝ) : Prop :=
  StrictMono x ∧ ∀ i, (legendre n).IsRoot (x i) ∧ x i ∈ Set.Ioo (-1:ℝ) 1

noncomputable def weight {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  2/((1-(x i)^2)*((legendre n).derivative.eval (x i))^2)

noncomputable def boundary {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  -1+∑ i : Fin n, if i.val<k then weight x i else 0

noncomputable def secondary {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  (boundary x i.val+boundary x (i.val+1))/2

noncomputable def partialMoment {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  -2*∑ i : Fin n, if i.val<k then x i*weight x i else 0

end Prove2MeLopezPousoSeguraNodes


