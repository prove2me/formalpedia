-- Prove2me | Definitions.hex_30.hex_1a.Def_NSWUGHard_GoodNodes
-- name    : NSWUGHard_GoodNodes
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:29.144733+00:00
-- url     : https://prove2.me/theorems/301a58eb-7adb-5240-8eca-4dba3135364a
-- title:
--   The functions f_b and the good nodes B'
-- statement:
--   For functions $f_a:\{0,1,2\}^R\to\mathbb R$ ($a\in A$), $f_b(x)=\mathbb E_{a\in\mathrm{Nbd}(b)}[f_a(x\circ\pi_{a,b})]$ (uniform average over the neighbours of $b$). A node $b\in B$ is good if $\mathrm{Inf}_i^{\le d}(f_b)>\tau$ for some $i\in[R]$; $B'$ is the set of good nodes.
-- source:
--   Vignesh Viswanathan, Improved Hardness Results for Nash Social Welfare, Budgeted Allocation and GAP via the Unique Games Conjecture, arXiv:2605.27098v2, proof of Theorem 4.1, NO case, p. 17 (PDF 17)

import Mathlib
import Definitions.hex_b0.hex_52.Def_NSWUGHard_UniqueGames
import Definitions.hex_96.hex_94.Def_NSWUGHard_Influence

noncomputable section
open Classical

namespace NSWUGHard

namespace UGInstance

variable (L : UGInstance)

/-- `f_b(x) = E_{a ∈ Nbd(b)}[f_a(x∘π_{a,b})]` (arXiv:2605.27098v2, p. 17), the average over the
neighbours `a` of `b` (uniform), where `(x∘π)_i = x_{π(i)}`. -/
def fB (f : Fin L.nA → (Fin L.R → Fin 3) → ℝ) (b : Fin L.nB) (x : Fin L.R → Fin 3) : ℝ :=
  (∑ a ∈ Finset.univ.filter (fun a => (a, b) ∈ L.E), f a (x ∘ ⇑(L.perm (a, b)))) /
    (L.degB b : ℝ)

/-- The good nodes `B' = {b ∈ B : ∃ i ∈ [R], Inf_i^{≤d}(f_b) > τ}` (p. 17). -/
def goodNodes (f : Fin L.nA → (Fin L.R → Fin 3) → ℝ) (d : ℕ) (τ : ℝ) : Finset (Fin L.nB) :=
  Finset.univ.filter (fun b => ∃ i : Fin L.R, τ < degInfluence (q := 2) (L.fB f b) d i)

end UGInstance

end NSWUGHard


