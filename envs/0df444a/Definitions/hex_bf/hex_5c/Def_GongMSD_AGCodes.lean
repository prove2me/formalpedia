-- Prove2me | Definitions.hex_bf.hex_5c.Def_GongMSD_AGCodes
-- name    : GongMSD_AGCodes
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:17:08.336648+00:00
-- url     : https://prove2.me/theorems/bf5c21e1-5c53-58bc-85a1-d49e826c5845
-- title:
--   Value of a function at a rational place and one-point AG codes $C_L(D,G)$
-- statement:
--   On the published function-field layer (chart places of $K/k$, normalized valuations $v_P$, divisors, $L(G)$, genus): $f(P)$ is the constant $c\in k$ with $v_P(f-c)\ge1$ (unique for $f$ regular at a degree-one place), rational points are places of degree one, $C_L(D,G)=\{(f(P_1),\dots,f(P_n)):f\in L(G)\}$ (taken as the span of these vectors, equal to the set when $\mathrm{supp}\,G\cap\mathrm{supp}\,D=\emptyset$), and $rQ$ the one-point divisor.
-- source:
--   Gong, Pattison, Rall, Wills, Magic State Distillation via Codes over Binary Extension Fields, arXiv:2608.09727v1, Sec. 5.2, pp. 42-43, Eq. (101); App. B.1, pp. 64-67

import Mathlib
import Definitions.hex_d5.hex_1e.Def_RiemannRoch_GenusCharts
import Definitions.hex_fd.hex_de.Def_GongMSD_Codes

set_option autoImplicit false

noncomputable section

open scoped Polynomial RatFunc

namespace GongMSD

/-!
# One-point algebraic-geometry codes `C_L(D, G)` on the published function-field layer

arXiv:2608.09727v1, Sec. 5.2 (pp. 42-43, Eq. (101)), App. B.1 (pp. 64-67).

The smooth projective curve `χ` over `K = F_q` is encoded, as in App. B.1, by its function field:
the published `RiemannRoch_*` chain presents a function field `K'` over `k` through a separating
transcendental `x` (`K'/k(x)` finite separable; every function field over a perfect field, in
particular over `F_q`, has such a presentation), with chart places `PlaceA k K'` (= places of
`K'/k`), normalized valuations `placeValuation` (multiplicative: `v(f) ≤ exp(n)` means
`v_P(f) ≥ -n`), place degrees `placeDegree`, divisors `DivisorA k K' = PlaceA →₀ ℤ`, Riemann-Roch
spaces `RRspace k K' G = L(G)`, the full constant field class `IsFullConstantField` and the genus
`genus k K' = max_D (deg D + 1 - ℓ(D))` (Riemann's definition). Rational points are places of
degree one.

This file adds the value of a function at a place, `f(P)`: the constant `c ∈ k` with
`v_P(f - c) > 0` (defined when `f` is regular at a degree-one place `P`), and the evaluation code
`C_L(D, G) = {(f(P_1), …, f(P_n)) : f ∈ L(G)}` (Eq. (101)), taken as the span of these vectors (the
evaluation is linear on `L(G)` when `supp G ∩ supp D = ∅`, so the span is the set itself).
-/

variable (k K : Type*) [Field k] [Field K] [Algebra k K] [Algebra k[X] K] [Algebra k⟮X⟯ K]
  [IsScalarTower k k[X] K] [IsScalarTower k[X] k⟮X⟯ K] [FunctionField k K]
  [Algebra.IsSeparable k⟮X⟯ K]

open FunctionField.Chart

open Classical in
/-- `f(P)`: the constant `c ∈ k` with `v_P(f - c) ≥ 1` (unique when `f` is regular at a degree-one
place `P`); `0` if there is none. -/
def evalAtPlace (P : PlaceA k K) (f : K) : k :=
  if h : ∃ c : k, placeValuation k K P (f - algebraMap k K c) < 1 then h.choose else 0

/-- A rational (degree-one) place. -/
def IsRationalPlace (P : PlaceA k K) : Prop := placeDegree k K P = 1

/-- `C_L(D, G) = {(f(P_1), …, f(P_n)) : f ∈ L(G)}` (Eq. (101)) for `D = P_1 + ⋯ + P_n`. -/
def agCode {n : ℕ} (P : Fin n → PlaceA k K) (G : DivisorA k K) : Submodule k (Fin n → k) :=
  Submodule.span k ((fun f : K => fun i => evalAtPlace k K (P i) f) '' (RRspace k K G : Set K))

/-- The one-point divisor `r Q`. -/
def onePointDivisor (Q : PlaceA k K) (r : ℤ) : DivisorA k K := Finsupp.single Q r

end GongMSD


