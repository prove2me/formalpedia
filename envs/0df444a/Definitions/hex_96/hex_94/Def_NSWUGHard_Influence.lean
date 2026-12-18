-- Prove2me | Definitions.hex_96.hex_94.Def_NSWUGHard_Influence
-- name    : NSWUGHard_Influence
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:58:35.84325+00:00
-- url     : https://prove2.me/theorems/96945e72-f3f2-5a85-9b24-0495e4d37f2f
-- title:
--   Influence and degree-d influence
-- statement:
--   For $f:[q]_0^R\to\mathbb R$ and a coordinate $i$, $\mathrm{Inf}_i(f)=\sum_{S\ni i}\mathbb E_x[f_S(x)^2]$, and the degree-$d$ influence is $\mathrm{Inf}_i^{\le d}(f)=\mathrm{Inf}_i(f^{\le d})$ (which equals $\sum_{S\ni i,\,|S|\le d}\mathbb E_x[f_S(x)^2]$).
-- source:
--   Vignesh Viswanathan, Improved Hardness Results for Nash Social Welfare, Budgeted Allocation and GAP via the Unique Games Conjecture, arXiv:2605.27098v2, Definition 2.3, p. 9 (PDF 9)

import Mathlib
import Definitions.hex_a5.hex_9d.Def_NSWUGHard_EfronStein

noncomputable section
open Classical

namespace NSWUGHard

/-- **Influence** of coordinate `i` (Definition 2.3, arXiv:2605.27098v2, p. 9):
`Inf_i(f) = Σ_{S ∋ i} E_x[f_S(x)²]`, with `f_S` the Efron–Stein components. -/
def influence {q R : ℕ} (f : Cube q R → ℝ) (i : Fin R) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin R) => i ∈ S), cubeExp (fun x => esComp f S x ^ 2)

/-- **Degree-`d` influence** (Definition 2.3, p. 9): `Inf_i^{≤d}(f) = Inf_i(f^{≤d})`, which the paper
notes equals `Σ_{S ∋ i, |S| ≤ d} E_x[f_S(x)²]`. -/
def degInfluence {q R : ℕ} (f : Cube q R → ℝ) (d : ℕ) (i : Fin R) : ℝ :=
  influence (lowDegPart f d) i

end NSWUGHard


