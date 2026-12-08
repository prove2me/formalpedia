-- Prove2me | Definitions.hex_fe.hex_0f.Def_ZSZLPCodes_OGSGenerators
-- name    : ZSZLPCodes_OGSGenerators
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:33:07.509929+00:00
-- url     : https://prove2.me/theorems/fe0f396d-0f80-5f1e-9c80-eea7e894f373
-- title:
--   Systematic (OGS) logical rows $z_g=(g,0,b^{-1}ag,0,0)$ and $x_g=(g,gcd^{-1},0,0,0)$ of (22)
-- statement:
--   Let $b$ and $d$ be units of $\mathbb F_2[G]$. The systematic seed codewords of $H_{\mathrm{left}}=(L[a]\ L[b])$ and $H_{\mathrm{right}}=(R[c]\ R[d])$ are $(1,\,b^{-1}a)$ and $(1,\,cd^{-1})$ (text after eq. (87)); their translates under the free right (resp. left) action are $(g,\,b^{-1}ag)$ and $(g,\,gcd^{-1})$. Embedded by $z_1=(c_1,0,c_2,0,0)$ and $x_1=(c_1,c_2,0,0,0)$ of eq. (21), they give the rows indexed by $g\in G$ of the logical bases of eq. (22):
--   $$z_g=(g,\ 0,\ b^{-1}a\,g,\ 0,\ 0),\qquad x_g=(g,\ g\,c\,d^{-1},\ 0,\ 0,\ 0),$$
--   read as binary vectors on five blocks of $|G|$ coordinates.
-- source:
--   Yifan Hong, Quantum LDPC codes with design rate 1/5 and good performance below 1000 physical qubits, arXiv:2607.27644v1, Appendix C.4, eqs. (83)–(87), pp. 56–57; Section 3.2, eqs. (21)–(22), p. 20

import Mathlib
import Definitions.hex_21.hex_25.Def_ZSZLPCodes_GroupAlgebra

namespace ZSZLPCodes

/-!
# Systematic (OGS) seed codewords and the logical bases `L_Z`, `L_X` of (22)

arXiv:2607.27644v1, Appendix C.4, eqs. (83)–(87) (pp. 56–57) and Section 3.2, eqs. (21)–(22)
(p. 20).

When `b` (resp. `d`) is a unit of `F₂[G]`, the systematic seed codewords of `H_left = (L[a] L[b])`
and `H_right = (R[c] R[d])` are `(1, b⁻¹a)` and `(1, c d⁻¹)` (text after (87)); under the column
identification `v ↔ Σ v_g g` their translates by `g` are `(g, b⁻¹a g)` (right action on `H_left`)
and `(g, g c d⁻¹)` (left action on `H_right`). Embedded through `z1 = (c₁, 0, c₂, 0, 0)` and
`x1 = (c₁, c₂, 0, 0, 0)` of (21), they are the rows `z_g` of `L_Z` and `x_g` of `L_X` in (22).
-/

variable {G : Type*} [Group G]

/-- Row `g` of `L_Z` (22): `z_g = (g, 0, b⁻¹a·g, 0, 0)`, for a unit `b`. -/
noncomputable def ogsZ (a : GA G) (b : (GA G)ˣ) (g : G) : Fin 5 × G → ZMod 2 :=
  blockVec ![MonoidAlgebra.single g 1, 0, ((b⁻¹ : (GA G)ˣ) : GA G) * a * MonoidAlgebra.single g 1,
    0, 0]

/-- Row `g` of `L_X` (22): `x_g = (g, g·c d⁻¹, 0, 0, 0)`, for a unit `d`. -/
noncomputable def ogsX (c : GA G) (d : (GA G)ˣ) (g : G) : Fin 5 × G → ZMod 2 :=
  blockVec ![MonoidAlgebra.single g 1, MonoidAlgebra.single g 1 * c * ((d⁻¹ : (GA G)ˣ) : GA G),
    0, 0, 0]

end ZSZLPCodes


