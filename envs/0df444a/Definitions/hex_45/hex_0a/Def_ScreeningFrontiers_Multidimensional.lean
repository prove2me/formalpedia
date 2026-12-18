-- Prove2me | Definitions.hex_45.hex_0a.Def_ScreeningFrontiers_Multidimensional
-- name    : ScreeningFrontiers_Multidimensional
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:10.141408+00:00
-- url     : https://prove2.me/theorems/450a44c4-1377-5618-9a2f-4f6cbffcb5eb
-- title:
--   Multidimensional types, comonotone coupling and $\delta$-closeness (Appendix B)
-- statement:
--   Finite $X$, types $w\in\mathbb R^X$ in $K=\prod_x[P(x,1),P(x,0)]$; (stochastic) mechanisms $K\to X\times\mathbb R$ ($\Delta(X)\times\mathbb R$), IC and IR on $K$; objective $E_\gamma[\lambda(w)(u-p)+p]$; $V(Y,\gamma)$ the supremum over mechanisms into $Y$. $\gamma$ has sold-alone demand curves $P$ if each $x$-marginal is the law of $P(x,U)$, $U\sim U[0,1]$; $\gamma_{mon}$ is the law of $(P(x,U))_x$. $\gamma,\gamma'$ are $\delta$-close if $K$ splits into finitely many measurable cells of sup-diameter $<\delta$ with equal masses. The induced one-dimensional model: $v(x,t)=P(x,1-t)$, $t\in[0,1]$.
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, Appendix B, pp. 72–73

import Mathlib

open MeasureTheory Set

namespace ScreeningFrontiers

variable {X : Type*} [Fintype X]

/-- A mechanism on multidimensional types (arXiv:2602.20087v2, Appendix B, p. 72): a type is a
value vector `w ∈ ℝ^X`; `alloc w ∈ A` (an allocation, or a lottery for a stochastic mechanism)
and `pay w`. -/
structure MDMech (X A : Type*) where
  /-- the allocation (or lottery) -/
  alloc : (X → ℝ) → A
  /-- the payment -/
  pay : (X → ℝ) → ℝ

/-- Value of the allocation `x` for the type `w`: `w_x`. -/
def detUtil (x : X) (w : X → ℝ) : ℝ := w x

/-- Expected value of the lottery `a` for the type `w`: `w · a = E_{x∼a}[w_x]`. -/
noncomputable def lotUtil [MeasurableSpace X] (a : Measure X) (w : X → ℝ) : ℝ := ∫ x, w x ∂a

variable {A : Type*}

/-- A feasible mechanism on the type space `K` with allocations in `Y` (p. 72): measurable, IC and
IR on `K`, with integrable value and payment under the type distribution `γ`. -/
def MDFeasible [MeasurableSpace A] (u : A → (X → ℝ) → ℝ) (K : Set (X → ℝ)) (Y : Set A)
    (γ : Measure (X → ℝ)) (m : MDMech X A) : Prop :=
  Measurable m.alloc ∧ Measurable m.pay ∧ Integrable (fun w => u (m.alloc w) w) γ ∧
    Integrable m.pay γ ∧ (∀ w ∈ K, m.alloc w ∈ Y) ∧
    (∀ w ∈ K, ∀ w' ∈ K, u (m.alloc w') w - m.pay w' ≤ u (m.alloc w) w - m.pay w) ∧
    (∀ w ∈ K, 0 ≤ u (m.alloc w) w - m.pay w)

/-- The objective `E[λ(v)(v·a(v) − p(v))] + E[p(v)]` (p. 72). -/
noncomputable def mdObjective (u : A → (X → ℝ) → ℝ) (γ : Measure (X → ℝ)) (lam : (X → ℝ) → ℝ)
    (m : MDMech X A) : ℝ :=
  ∫ w, (lam w * (u (m.alloc w) w - m.pay w) + m.pay w) ∂γ

/-- The optimal objective value `V(Y,γ)` over feasible mechanisms with allocations in `Y`
(p. 74), in `EReal`. -/
noncomputable def mdValue [MeasurableSpace A] (u : A → (X → ℝ) → ℝ) (K : Set (X → ℝ))
    (γ : Measure (X → ℝ)) (lam : (X → ℝ) → ℝ) (Y : Set A) : EReal :=
  ⨆ (m : MDMech X A) (_ : MDFeasible u K Y γ m), ((mdObjective u γ lam m : ℝ) : EReal)

/-- The compact product type space determined by the sold-alone demand curves:
`K = ∏_x [P(x,1), P(x,0)]` (p. 73: it contains the supports of all distributions under
consideration). -/
def typeBox (P : X → ℝ → ℝ) : Set (X → ℝ) := {w | ∀ x, w x ∈ Icc (P x 1) (P x 0)}

/-- `γ` has sold-alone demand curves `{P(x,·)}` (p. 73): the `x`-marginal of `γ` is the law of
`P(x,U)` with `U ∼ U[0,1]` (so `P(x,q)` is the `(1 − q)`-quantile of the `x`-marginal). -/
def HasDemandCurves (γ : Measure (X → ℝ)) (P : X → ℝ → ℝ) : Prop :=
  ∀ x, γ.map (fun w => w x) = (volume.restrict (Icc (0 : ℝ) 1)).map (P x)

/-- The comonotonic distribution `γ_mon` with sold-alone demand curves `{P(x,·)}` (the
Fréchet–Hoeffding coupling, p. 73): the law of `(P(x,U))_{x ∈ X}` with one `U ∼ U[0,1]`. -/
noncomputable def comonotoneLaw (P : X → ℝ → ℝ) : Measure (X → ℝ) :=
  (volume.restrict (Icc (0 : ℝ) 1)).map (fun q x => P x q)

/-- `γ` and `γ'` are `δ`-close on `K` (Madarász and Prat 2017; p. 73): `K` is partitioned into
finitely many disjoint measurable cells of sup-norm diameter `< δ` on which `γ` and `γ'` agree. -/
def IsDeltaClose (δ : ℝ) (K : Set (X → ℝ)) (γ γ' : Measure (X → ℝ)) : Prop :=
  ∃ (k : ℕ) (S : Fin k → Set (X → ℝ)), (∀ j, MeasurableSet (S j)) ∧
    Pairwise (fun i j => Disjoint (S i) (S j)) ∧ (⋃ j, S j) = K ∧
    (∀ j, ∀ w ∈ S j, ∀ w' ∈ S j, dist w w' < δ) ∧ ∀ j, γ (S j) = γ' (S j)

/-- The one-dimensional model induced by the demand curves (p. 73): types `t ∈ [0,1]` uniform and
`v(x,t) := P(x, 1 − t)`. -/
def valueFromDemand (P : X → ℝ → ℝ) : X → ℝ → ℝ := fun x t => P x (1 - t)

/-- Its type derivative `v_t(x,t) = −∂_q P(x, 1 − t)`. -/
noncomputable def derivFromDemand (P : X → ℝ → ℝ) : X → ℝ → ℝ :=
  fun x t => -derivWithin (P x) (Icc 0 1) (1 - t)

end ScreeningFrontiers


