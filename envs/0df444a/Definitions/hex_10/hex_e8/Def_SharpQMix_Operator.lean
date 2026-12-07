-- Prove2me | Definitions.hex_10.hex_e8.Def_SharpQMix_Operator
-- name    : SharpQMix_Operator
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:42:10.789598+00:00
-- url     : https://prove2.me/theorems/10e8729a-b078-55a6-b137-5a7228533508
-- title:
--   Admissible pairs $0\le A\le B$ in $\mathcal S_1(\mathcal H)$, $\mathcal H_0=(\ker B)^\perp$, eigenbases, $\log B$ on $D_0$ and the form $c(x,y)$
-- statement:
--   Let $\mathcal H$ be a complex Hilbert space, $\mathcal S_1(\mathcal H)$ the trace-class operators and $\|\cdot\|_1$ the trace norm.
--
--   1. A pair $(A,B)$ is **admissible** with parameter $p$ if $A,B\in\mathcal S_1(\mathcal H)$ are positive, $0\le A\le B$, $\operatorname{Tr}A=p\in[0,1]$ and $\operatorname{Tr}B=1$ (Eq. (4)).
--   2. $\mathcal H_0=(\ker B)^\perp$. An orthonormal basis $(e_j)$ of $\mathcal H_0$ is an **eigenbasis** of $B|_{\mathcal H_0}$ if $Be_j=b_je_j$ for all $j$, where $b_j=\langle e_j,Be_j\rangle$.
--   3. $D_0=\operatorname{span}\{e_j\}$ (finite linear combinations), and $\log B$ acts on $D_0$ by $e_j\mapsto\log b_j\,e_j$.
--   4. A bounded operator $D$ on $\mathcal H_0$ **represents** the sesquilinear form
--   $$
--   c(x,y)=\langle x,A\log B\,y\rangle-\langle\log B\,x,Ay\rangle,\qquad x,y\in D_0
--   $$
--   (Eq. (5)) if $\langle x,Dy\rangle=c(x,y)$ for all $x,y\in D_0$.
--   5. For a Hilbert basis $(f_i)$ of $\mathcal H$, $\operatorname{Tr}X=\sum_i\langle f_i,Xf_i\rangle$.
--
--   These are the objects of Theorem 1, where $\log B$ is unbounded when $\dim\mathcal H_0=\infty$ and the commutator $[A,\log B]$ is only defined as a form.
--
--   **Formalization Note** $\mathcal S_1(\mathcal H)$ and $\|\cdot\|_1$ are the published `TeschlQM.TraceClass.IsTraceClass` and `schattenNorm 1` (valued in $[0,\infty]$). For a positive trace-class operator the trace equals the trace norm, so $\operatorname{Tr}A=p$ and $\operatorname{Tr}B=1$ are written $\|A\|_1=p$, $\|B\|_1=1$. $\log B$ on $D_0$ is $x\mapsto\sum_j\log b_j\langle e_j,x\rangle e_j$, a finite sum for $x\in D_0$; it is never formed by functional calculus on $\mathcal H$, where $\log$ is discontinuous at the accumulation point $0$ of the spectrum. The basis trace $\sum_i\langle f_i,Xf_i\rangle$ is absolutely convergent and basis independent for trace-class $X$.
-- source:
--   A. Stottmeister, Sharp Quantum Entropy Mixing Rates and the Operator Layer Cake Theorem, arXiv:2609.39814v1, Theorem 1, Eqs. (4)–(5), p. 1; Appendix, Eq. (29), p. 5

import Mathlib
import Definitions.hex_35.hex_d6.Def_TeschlQM_TraceClass_schattenClass

/-!
# Admissible pairs on a Hilbert space and the form `c(x, y)` of Theorem 1

A. Stottmeister, arXiv:2609.39814v1, Theorem 1, Eqs. (4)–(5), p. 1, and Appendix, Eq. (29), p. 5.

* `S₁(H)` is the published trace class `TeschlQM.TraceClass.IsTraceClass`; `‖·‖₁` is
  `TeschlQM.TraceClass.schattenNorm 1` (valued in `[0, ∞]`).
* For a positive trace-class operator the trace equals its trace norm, `Tr A = ‖A‖₁`; this is how
  `Tr A = p`, `Tr B = 1` are written.
* `H₀ = (ker B)^⊥`; an orthonormal eigenbasis `(e_j)` of `B|H₀` with `B e_j = b_j e_j`; `D₀` the
  linear span of the `e_j`; `log B` acts on `D₀` by `e_j ↦ log b_j · e_j`.
-/

open scoped InnerProductSpace

noncomputable section

namespace SharpQMix

open TeschlQM.TraceClass

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The admissibility conditions (4): `A, B ∈ S₁(H)` positive, `0 ≤ A ≤ B`, `Tr A = p ∈ [0, 1]`,
`Tr B = 1`. For positive trace-class operators the trace is the trace norm `‖·‖₁`. -/
def IsAdmissible (A B : H →L[ℂ] H) (p : ℝ) : Prop :=
  A.IsPositive ∧ B.IsPositive ∧ (B - A).IsPositive ∧ IsTraceClass A ∧ IsTraceClass B ∧
    p ∈ Set.Icc (0 : ℝ) 1 ∧ schattenNorm 1 A = ENNReal.ofReal p ∧ schattenNorm 1 B = 1

/-- `H₀ = (ker B)^⊥`. -/
abbrev H0 (B : H →L[ℂ] H) : Submodule ℂ H := (LinearMap.ker (B : H →ₗ[ℂ] H))ᗮ

/-- The eigenvalue `b_j = ⟨e_j, B e_j⟩` attached to the basis vector `e_j` of `H₀`. -/
noncomputable def eigB (B : H →L[ℂ] H) {ι : Type*} (e : HilbertBasis ι ℂ (H0 B)) (j : ι) : ℝ :=
  (⟪((e j : H0 B) : H), B ((e j : H0 B) : H)⟫_ℂ).re

/-- `(e_j)` is an orthonormal eigenbasis of `B|H₀`: `B e_j = b_j e_j` for every `j` (Eq. (29)). -/
def IsEigenbasis (B : H →L[ℂ] H) {ι : Type*} (e : HilbertBasis ι ℂ (H0 B)) : Prop :=
  ∀ j, B ((e j : H0 B) : H) = ((eigB B e j : ℝ) : ℂ) • ((e j : H0 B) : H)

/-- `D₀ = span{e_j}`, the linear (algebraic) span of the eigenbasis. -/
def D0 (B : H →L[ℂ] H) {ι : Type*} (e : HilbertBasis ι ℂ (H0 B)) : Submodule ℂ (H0 B) :=
  Submodule.span ℂ (Set.range (fun j => (e j : H0 B)))

/-- `log B` on `D₀`: `x ↦ ∑_j log b_j ⟨e_j, x⟩ e_j` (a finite sum for `x ∈ D₀`), i.e. the linear
map with `e_j ↦ log b_j · e_j`. Only applied to `x ∈ D₀`. -/
noncomputable def logOnD0 (B : H →L[ℂ] H) {ι : Type*} (e : HilbertBasis ι ℂ (H0 B))
    (x : H0 B) : H0 B :=
  ∑' j, ((Real.log (eigB B e j) : ℂ) * ⟪(e j : H0 B), x⟫_ℂ) • (e j : H0 B)

/-- `D` is a representative on `H₀` of the sesquilinear form (5),
`c(x, y) = ⟨x, A log B y⟩ − ⟨log B x, A y⟩` for `x, y ∈ D₀`: `⟨x, D y⟩ = c(x, y)`. -/
def RepresentsForm (A B : H →L[ℂ] H) {ι : Type*} (e : HilbertBasis ι ℂ (H0 B))
    (D : H0 B →L[ℂ] H0 B) : Prop :=
  ∀ x ∈ D0 B e, ∀ y ∈ D0 B e,
    ⟪(x : H), ((D y : H0 B) : H)⟫_ℂ =
      ⟪(x : H), A ((logOnD0 B e y : H0 B) : H)⟫_ℂ - ⟪((logOnD0 B e x : H0 B) : H), A (y : H)⟫_ℂ

/-- The trace `Tr X = ∑_i ⟨e_i, X e_i⟩` computed in a Hilbert basis `e` of `H` (absolutely
convergent and basis independent for trace-class `X`). -/
noncomputable def traceIn {ι : Type*} (e : HilbertBasis ι ℂ H) (X : H →L[ℂ] H) : ℂ :=
  ∑' i, ⟪(e i : H), X (e i)⟫_ℂ

end SharpQMix

end


