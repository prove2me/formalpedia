-- Prove2me | Definitions.hex_a4.hex_56.Def_ModularHypQEC_Homology
-- name    : ModularHypQEC_Homology
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:00:08.025916+00:00
-- url     : https://prove2.me/theorems/a456587e-0fac-5996-b62a-6e98518a7837
-- title:
--   Finite 2-complexes over $\mathbb F_2$: cycles, boundaries, $H_1\neq0$, systoles; the median of three
-- statement:
--   A finite 2-complex has finite sets of vertices, edges and faces with incidence numbers mod 2; its boundary maps are $\partial_1:C_1\to C_0$ and $\partial_2:C_2\to C_1$ over $\mathbb F_2$. A cycle is a set of edges (a 1-chain, combined by symmetric difference) with $\partial_1c=0$; it is homologically trivial when it is the boundary $\partial_2b$ of a set of faces, and the cycles modulo the trivial ones form $H_1(\Sigma;\mathbb F_2)$ (Section S9, SI p. 66). The length of a chain is its number of edges, and the systole is the minimum length of a homologically non-trivial cycle ($\infty$ if every cycle bounds). $H_1\neq0$ means some cycle does not bound.
--
--   The median of three values $a,b,c\in\mathbb N\cup\{\infty\}$ is the second smallest, $\max(\min(a,b),\min(\max(a,b),c))$.
-- source:
--   Higgott, Sayginel, Heras, He, Jochym-O'Connor, Senior, Zhang, Edlich, Spencer, McEwen, Gidney, Bausch, Kohli, Neven, Low-Overhead Quantum Error Correction with Boundary-Connected Planar Modules, arXiv:2610.03682v1, Section S9, SI p. 66 (PDF 85); Section S10 B, SI pp. 78-79 (PDF 97-98)

import Mathlib

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace ModularHypQEC

/-!
# Finite 2-complexes over `𝔽₂`, cycles, boundaries, homological non-triviality and systoles

Higgott et al., arXiv:2610.03682v1, Section S9 (SI p. 66 = PDF 85) and Section S10 B
(SI pp. 78-79 = PDF 97-98).

A finite 2-complex is given by finite sets of vertices `V`, edges `E` and faces `F` and the
`𝔽₂` incidence numbers `d1 e v` (vertex `v` is an endpoint of `e`, counted mod 2) and
`d2 f e` (edge `e` lies on the boundary of `f`, counted mod 2). The boundary maps are
`∂₁ c = Σ_e c_e d1 e` and `∂₂ b = Σ_f b_f d2 f`.

A cycle is a 1-chain (a set of edges under symmetric difference) with `∂₁ c = 0`; it is
homologically trivial when it is the boundary `∂₂ b` of a set of faces, so the classes of
cycles modulo boundaries form `H₁(Σ; 𝔽₂)` (Section S9). The systole is the minimum number of
edges of a homologically non-trivial cycle (`⊤` if every cycle bounds).
-/

/-- A finite 2-complex with `𝔽₂` incidence numbers. -/
structure F2Complex where
  /-- vertices -/
  V : Type
  /-- edges -/
  E : Type
  /-- faces -/
  F : Type
  [fV : Fintype V]
  [fE : Fintype E]
  [fF : Fintype F]
  [dV : DecidableEq V]
  [dE : DecidableEq E]
  [dF : DecidableEq F]
  /-- `d1 e v`: incidence of the vertex `v` on the edge `e`, mod 2 -/
  d1 : E → V → ZMod 2
  /-- `d2 f e`: incidence of the edge `e` on the face `f`, mod 2 -/
  d2 : F → E → ZMod 2

attribute [instance] F2Complex.fV F2Complex.fE F2Complex.fF F2Complex.dV F2Complex.dE
  F2Complex.dF

namespace F2Complex

variable (K : F2Complex)

/-- The boundary `∂₁ : C₁ → C₀`. -/
def bd1 (c : K.E → ZMod 2) : K.V → ZMod 2 := fun v => ∑ e, K.d1 e v * c e

/-- The boundary `∂₂ : C₂ → C₁`. -/
def bd2 (b : K.F → ZMod 2) : K.E → ZMod 2 := fun e => ∑ f, K.d2 f e * b f

/-- A 1-cycle: `∂₁ c = 0`. -/
def IsCycle (c : K.E → ZMod 2) : Prop := K.bd1 c = 0

/-- A 1-boundary (homologically trivial chain): `c = ∂₂ b` for a set of faces `b`. -/
def IsBoundary (c : K.E → ZMod 2) : Prop := ∃ b : K.F → ZMod 2, K.bd2 b = c

/-- The number of edges of a 1-chain. -/
def chainWeight (c : K.E → ZMod 2) : ℕ := (Finset.univ.filter fun e => c e ≠ 0).card

/-- The systole: the minimum number of edges of a homologically non-trivial cycle
(`⊤` if there is none). -/
def systole : ℕ∞ :=
  ⨅ (c : K.E → ZMod 2) (_ : K.IsCycle c) (_ : ¬ K.IsBoundary c), (K.chainWeight c : ℕ∞)

/-- `H₁(K; 𝔽₂) ≠ 0`: some cycle is not a boundary. -/
def HasNontrivialHomology : Prop := ∃ c : K.E → ZMod 2, K.IsCycle c ∧ ¬ K.IsBoundary c

end F2Complex

/-- The median of three values: the second smallest. -/
def median3 (a b c : ℕ∞) : ℕ∞ := max (min a b) (min (max a b) c)

end ModularHypQEC


