-- Prove2me | Definitions.hex_52.hex_2b.Def_InfoCausalityGW_Ired
-- name    : InfoCausalityGW_Ired
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:25.362689+00:00
-- url     : https://prove2.me/theorems/522bff28-03f0-5000-8eaf-2b7dc0648777
-- title:
--   Redundant information I_red (D7)-(D8)
-- statement:
--   From the laws $p(r,g_1)$ and $p(r,g_2)$: $C_i=\operatorname{conv}\{p(R|G_i=g):p(G_i=g)>0\}$,
--   $$I_\pi(G_1\searrow G_2)=I(R:G_1)-\sum_gp(G_1=g)\min_{v\in C_2}D_{KL}(p(R|G_1=g)\,\|\,v)\quad(D7)$$
--   and $I_{red}(R;G_1,G_2)=\min\{I_\pi(G_1\searrow G_2),I_\pi(G_2\searrow G_1)\}$ (D8).
--
--   **Formalization Note** The minimum is written as the infimum over the $v\in C_2$ whose support contains that of $p(R|G_1=g)$ (for the others $D_{KL}=+\infty$); this set contains $p(R)\in C_2$, the divergences are $\ge0$, and the infimum is attained, so it is the paper's minimum.
-- source:
--   arXiv:2610.06604v1, Appendix D, Eqs. (D7)-(D8), p. 26

import Mathlib
import Definitions.hex_a8.hex_5d.Def_InfoCausalityGW_Info

/-!
# Redundant information `I_red` (Yu–Scarani / Harder–Salge–Polani)

Pompili and Weilenmann, arXiv:2610.06604v1, Appendix D, Eqs. (D7)–(D8) (p. 26).

The inputs are the two marginal laws `p1 (r, g1) = p(R = r, G1 = g1)` and
`p2 (r, g2) = p(R = r, G2 = g2)` (with the same marginal on `R`).
-/

namespace InfoCausalityGW

open scoped BigOperators

noncomputable section

open Classical

variable {R G1 G2 : Type} [Fintype R] [Fintype G1] [Fintype G2]

/-- `p(G = g) = ∑_r p(r, g)`. -/
def margG {G : Type} [Fintype G] (p : R × G → ℝ) (g : G) : ℝ := ∑ r, p (r, g)

/-- The conditional law `p(R | G = g)`. -/
def condR {G : Type} (p : R × G → ℝ) (pg : ℝ) (g : G) : R → ℝ := fun r => p (r, g) / pg

/-- `C = conv{p(R | G = g) : p(G = g) > 0}`. -/
def condHull {G : Type} [Fintype G] (p : R × G → ℝ) : Set (R → ℝ) :=
  convexHull ℝ {v | ∃ g, 0 < margG p g ∧ v = condR p (margG p g) g}

/-- `I_π(G1 ↘ G2) = I(R : G1) − ∑_g p(G1 = g) min_{v ∈ C2} D(p(R | G1 = g) ‖ v)` (D7). The
minimum runs over the `v ∈ C2` whose support contains that of `p(R | G1 = g)` (outside this set
the divergence is `+∞`); this set contains `p(R) ∈ C2`, and the infimum is attained. -/
def Ipi (p1 : R × G1 → ℝ) (p2 : R × G2 → ℝ) : ℝ :=
  mi p1 (fun t => t.1) (fun t => t.2) -
    ∑ g, margG p1 g *
      sInf {D | ∃ v ∈ condHull p2, (∀ r, 0 < condR p1 (margG p1 g) g r → 0 < v r) ∧
        D = klDiv (condR p1 (margG p1 g) g) v}

/-- Redundant information `I_red(R; G1, G2) = min{I_π(G1 ↘ G2), I_π(G2 ↘ G1)}` (D8). -/
def Ired (p1 : R × G1 → ℝ) (p2 : R × G2 → ℝ) : ℝ :=
  min (Ipi p1 p2) (Ipi p2 p1)

end

end InfoCausalityGW


