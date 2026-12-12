-- Prove2me | Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart
-- name    : FiniteEnergyPlane_GraphChart
-- status  : Definition
-- author  : @Mazecto
-- created : 2026-12-12T17:58:54.427597+00:00
-- url     : https://prove2.me/theorems/bec3fd19-e283-51df-8e9d-9107d8278d4a
-- title:
--   Weighted Sobolev spaces, graph charts and the graph Cauchy--Riemann operator over a punctured disk
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with contact planes $\xi$, and identify the symplectization $\mathbb{R}\times S$ with $\mathbb{R}^4\setminus\{0\}$ through $y=e^{2a}x$ with $x\in S$; write $\varphi(y)=(a(y),\pi(y))\in\mathbb{R}\times\mathbb{R}^4$. Fix a finite set $\Gamma_0$ in the open unit disk $D$ and put
--   $$w(z)=\prod_{z_j\in\Gamma_0}|z-z_j| .$$
--
--   **Weighted Sobolev spaces.** Let $\mu$ be Lebesgue measure on $D$ with density $w^{-2}$; near each puncture, in the cylindrical coordinates $z=z_j+e^{-2\pi(s+it)}$, it is comparable to $ds\,dt$. For $v:\mathbb{C}\to\mathbb{C}$ the weighted 2-jet is $(v,\,w\,Dv,\,w^2D^2v)$ and for $g:\mathbb{C}\to\mathbb{C}$ the weighted 1-jet is $(g,\,w\,Dg)$, taken as classes in $L^4(\mu)$ (or $0$ when a component is not in $L^4(\mu)$).
--   - $W^{2,4}_{\Gamma_0}$ is the closure, in the product of $L^4(\mu)$ spaces, of the span of the weighted 2-jets of smooth $v$ that vanish near $\Gamma_0$ and are real on the unit circle. It is the space $W^{2,4}$ of the cylindrical metric on $\overline D\setminus\Gamma_0$, with real boundary values.
--   - $W^{1,4}_{\Gamma_0}$ is the closure of the span of the weighted 1-jets of smooth $g$ that vanish near $\Gamma_0$.
--
--   **Graph Cauchy–Riemann operator.** Let $\Phi:\mathbb{C}\times\mathbb{C}\to\mathbb{R}^4$ and let $\tilde J$ be a field of linear maps on $\mathbb{R}^4$. For $q=(z,b,P)$ with $P:\mathbb{C}\to\mathbb{C}$ real linear, put $D=D\Phi(z,b)$ and $y=D^{-1}\tilde J(\Phi(z,b))\,D(1,P1)$, where $D^{-1}$ is the inverse when $D$ is invertible and $0$ otherwise. The *graph defect* is
--   $$G_{\Phi,\tilde J}(z,b,P)=y_2-P\,y_1\in\mathbb{C}.$$
--   When $D$ is invertible it vanishes exactly when the plane spanned by $(1,P1)$ and $(i,Pi)$ is invariant under $\Phi^*\tilde J$. The weighted 1-jet of $z\mapsto w(z)\,G_{\Phi,\tilde J}(z,v(z),Dv(z))$ is computed from $(v,Dv,D^2v)$ by the chain rule. Applied to almost-everywhere representatives of a weighted 2-jet $(v,\,w\,Dv,\,w^2D^2v)$, this gives the *graph Cauchy–Riemann map*. For a family $p\mapsto J_p$ of complex structures on $\xi$ and the $\mathbb{R}$-invariant extensions $\tilde J_p$, the operator
--   $$\Lambda\times W^{2,4}_{\Gamma_0}\to W^{1,4}_{\Gamma_0},\qquad (p,x)\mapsto\text{graph Cauchy–Riemann map of }(\Phi,\tilde J_p)\text{ at }x$$
--   takes the value $0$ wherever that map leaves $W^{1,4}_{\Gamma_0}$.
--
--   **Graph charts.** Let $e$ embed the disk $B_\rho$ into $S$ and let $u_0$ be a punctured disk with punctures $\Gamma_0$. A map $\Phi$ is a *graph chart of width $c>0$ around $(\Gamma_0,u_0)$* if, for some $R>1$:
--   1. $\Phi$ is smooth on $(B_R\setminus\Gamma_0)\times B_c$; there it avoids $0$ and its derivative is bijective;
--   2. $\Phi(z,0)=u_0(z)$ for $z\in\overline D\setminus\Gamma_0$;
--   3. $\Phi(z,b)\in e(B_\rho)$ for $|z|=1$ and real $b$ with $|b|<c$;
--   4. at each $z_j\in\Gamma_0$ there are $T>0$ and a smooth map $\Psi_0:\mathbb{R}\times\mathbb{C}\to\mathbb{R}\times\mathbb{R}^4$, $1$-periodic in its first variable, such that the model $(s,t,b)\mapsto(-Ts,0)+\Psi_0(t,b)$ has injective derivative for $|b|\le c$, and
--   $$(s,t,b)\mapsto\varphi\big(\Phi(z_j+e^{-2\pi(s+it)},b)\big)-\big((-Ts,0)+\Psi_0(t,b)\big)$$
--   tends to $0$ in $C^\infty$ as $s\to\infty$, uniformly in $t$ and in $b\in B_c$.
--
--   These objects describe the punctured pseudoholomorphic disks near $u_0$, with boundary on $e(B_\rho)$ and negative punctures, as graphs over $u_0$ in a tubular chart. They are used for local Fredholm descriptions of such disks.
--
--   **Formalization Note** $w$ is `cylWeight Γ₀`; $\mu$ is `cylDiskMeasure Γ₀`, the `withDensity` of `volume.restrict (ball 0 1)` with density `ENNReal.ofReal ((cylWeight Γ₀ z)⁻¹ ^ 2)`; `CylLp Γ₀ X` is `Lp X 4 (cylDiskMeasure Γ₀)`. Jets use `iteratedFDeriv ℝ k` with values in `ℂ [×k]→L[ℝ] ℂ` (`cylJet2`, `cylJet1`, with `cylLpOrZero`). "Vanishing near $\Gamma_0$" means $0$ on some $r$-neighbourhood of $\Gamma_0$, and "real on the unit circle" is `(v (ccwLoop 1 t)).im = 0`. The spaces are `cylW2p Γ₀` and `cylW1p Γ₀`, `Submodule.topologicalClosure` of `Submodule.span`. The graph defect is `graphDbarPoint Φ J̃ (z, b, P)` with `P : ℂ [×1]→L[ℝ] ℂ`, $D^{-1}$ = `ContinuousLinearMap.inverse`. The chain-rule jet is `graphDbarJet`, the map on jets `graphDbarMap`, and the operator `graphDbarOp H J Φ Γ₀ : Λ × cylW2p Γ₀ → cylW1p Γ₀` with $\tilde J_p$ = `Jtilde H (J p)`. The chart condition is `IsGraphChart H e ρ Γ₀ u₀ c Φ`, where $\varphi$ is `symplCoord H` and $z_j+e^{-2\pi(s+it)}$ is `cylEndAt z_j s t`. The $C^\infty$ convergence is stated as: for every $k$ and $\varepsilon>0$ there is $S$ with `‖iteratedFDeriv ℝ k (difference) (s, t, b)‖ < ε` for $s\ge S$, all $t$ and $b\in B_c$.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, Topics in Nonlinear Analysis (1999), Section 11 (local model: the chart Phi : D x B -> R x M with Phi(z,0) = u_0(z), graphs v : D -> B with v(dD) in R x {0}, and the section H(J, v)); cylindrical coordinates at the punctures as in Section 4

import Definitions.hex_6f.hex_ea.Def_FiniteEnergyPlane_ExpC1Close
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.Normed.Module.Multilinear.Curry

/-!
# Graph charts over a punctured disk and the graph Cauchy–Riemann operator

Setting of `FiniteEnergyPlane_SpanningDisk` and `FiniteEnergyPlane_ExpC1Close` for `n = 1`:
`S = H⁻¹(1) ⊂ V 1 = ℝ⁴` strictly star-shaped, the symplectization `ℝ × S` is `V 1 \ {0}`, and a
punctured disk is a map on the closed unit disk minus a finite set `Γ₀` of punctures.

* `cylWeight Γ₀ z = ∏_{w ∈ Γ₀} |z - w|`, comparable to the distance to `Γ₀` on the unit disk.
* `cylDiskMeasure Γ₀`: Lebesgue measure on the open unit disk with density `cylWeight Γ₀ ^ (-2)`
  (comparable to the cylindrical area `ds dt` near each puncture).
* `CylLp Γ₀ X`: `L⁴` of that measure with values in `X`.
* `cylJet2 Γ₀ v = (v, w Dv, w² D²v)` and `cylJet1 Γ₀ g = (g, w Dg)` with `w = cylWeight Γ₀`, as
  `L⁴` classes (`0` where not in `L⁴`).
* `cylW2p Γ₀`: closure of the 2-jets of smooth `v : ℂ → ℂ`, real on the unit circle and vanishing
  near `Γ₀` (the space `W^{2,4}` of the cylindrical metric with real boundary values).
* `cylW1p Γ₀`: closure of the 1-jets of smooth `g : ℂ → ℂ` vanishing near `Γ₀` (the space
  `W^{1,4}` of the cylindrical metric).
* `graphDbarPoint Φ J̃ (z, b, P)`: the fibre defect of the graph of `v` (with `v z = b`, `Dv z = P`)
  in the chart `Φ : ℂ × ℂ → V 1`.
* `graphDbarOp H J Φ Γ₀ : Λ × cylW2p Γ₀ → cylW1p Γ₀`: the induced operator, applied to
  `z ↦ cylWeight Γ₀ z • graphDbarPoint Φ J̃_q (z, v z, Dv z)`.
* `IsGraphChart H e ρ Γ₀ u₀ c Φ`: `Φ` is a tubular chart of width `c` around `u₀` with fibres in
  `e(B_ρ)` over the boundary circle and cylindrical asymptotics at the punctures.
-/

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal

noncomputable section

instance fact_one_le_four_ennreal_cyl : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The weight `∏_{w ∈ Γ₀} |z - w|`. -/
def cylWeight (Γ₀ : Finset ℂ) (z : ℂ) : ℝ := ∏ w ∈ Γ₀, ‖z - w‖

/-- Lebesgue measure on the open unit disk with density `cylWeight Γ₀ ^ (-2)`. -/
def cylDiskMeasure (Γ₀ : Finset ℂ) : Measure ℂ :=
  (volume.restrict (ball (0 : ℂ) 1)).withDensity fun z => ENNReal.ofReal ((cylWeight Γ₀ z)⁻¹ ^ 2)

/-- `L⁴` of `cylDiskMeasure Γ₀` with values in `X`. -/
abbrev CylLp (Γ₀ : Finset ℂ) (X : Type) [NormedAddCommGroup X] := Lp X 4 (cylDiskMeasure Γ₀)

open Classical in
/-- The class of `f` in `CylLp Γ₀ X`, or `0` if `f ∉ L⁴`. -/
def cylLpOrZero (Γ₀ : Finset ℂ) {X : Type} [NormedAddCommGroup X] (f : ℂ → X) : CylLp Γ₀ X :=
  if h : MemLp f 4 (cylDiskMeasure Γ₀) then h.toLp f else 0

/-- Weighted `L⁴` 2-jets `(v, w Dv, w² D²v)` of maps `ℂ → ℂ`. -/
abbrev CylJet2 (Γ₀ : Finset ℂ) :=
  CylLp Γ₀ ℂ × CylLp Γ₀ (ℂ [×1]→L[ℝ] ℂ) × CylLp Γ₀ (ℂ [×2]→L[ℝ] ℂ)

/-- Weighted `L⁴` 1-jets `(g, w Dg)` of maps `ℂ → ℂ`. -/
abbrev CylJet1 (Γ₀ : Finset ℂ) := CylLp Γ₀ ℂ × CylLp Γ₀ (ℂ [×1]→L[ℝ] ℂ)

/-- The weighted 2-jet `(v, w Dv, w² D²v)` of `v`, `w = cylWeight Γ₀`. -/
def cylJet2 (Γ₀ : Finset ℂ) (v : ℂ → ℂ) : CylJet2 Γ₀ :=
  (cylLpOrZero Γ₀ v, cylLpOrZero Γ₀ (fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z),
    cylLpOrZero Γ₀ (fun z => (cylWeight Γ₀ z) ^ 2 • iteratedFDeriv ℝ 2 v z))

/-- The weighted 1-jet `(g, w Dg)` of `g`, `w = cylWeight Γ₀`. -/
def cylJet1 (Γ₀ : Finset ℂ) (g : ℂ → ℂ) : CylJet1 Γ₀ :=
  (cylLpOrZero Γ₀ g, cylLpOrZero Γ₀ (fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 g z))

/-- Smooth maps `ℂ → ℂ` vanishing near `Γ₀`. -/
def cylTestMaps (Γ₀ : Finset ℂ) : Set (ℂ → ℂ) :=
  {g | ContDiff ℝ ∞ g ∧ ∃ r > 0, ∀ z : ℂ, (∃ w ∈ Γ₀, ‖z - w‖ < r) → g z = 0}

/-- Smooth maps `ℂ → ℂ`, real on the unit circle, vanishing near `Γ₀`. -/
def cylTestSections (Γ₀ : Finset ℂ) : Set (ℂ → ℂ) :=
  {v | v ∈ cylTestMaps Γ₀ ∧ ∀ t : ℝ, (v (ccwLoop 1 t)).im = 0}

/-- `W^{2,4}` of the cylindrical metric with real boundary values: the closure of the weighted
2-jets of `cylTestSections Γ₀`. -/
def cylW2p (Γ₀ : Finset ℂ) : Submodule ℝ (CylJet2 Γ₀) :=
  (Submodule.span ℝ (cylJet2 Γ₀ '' cylTestSections Γ₀)).topologicalClosure

/-- `W^{1,4}` of the cylindrical metric: the closure of the weighted 1-jets of `cylTestMaps Γ₀`. -/
def cylW1p (Γ₀ : Finset ℂ) : Submodule ℝ (CylJet1 Γ₀) :=
  (Submodule.span ℝ (cylJet1 Γ₀ '' cylTestMaps Γ₀)).topologicalClosure

/-- The fibre defect of the graph `z ↦ (z, v z)` in the chart `Φ` at `q = (z, b, P)`, with `v z = b`
and `Dv z = P`: with `D = DΦ(z, b)` and `y = D⁻¹ J̃(Φ(z, b)) D (1, P 1)`, the value is
`y.2 - P y.1`. It vanishes iff the tangent plane of the graph is invariant under `Φ^* J̃`. -/
def graphDbarPoint (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1)
    (q : ℂ × ℂ × (ℂ [×1]→L[ℝ] ℂ)) : ℂ :=
  let P := continuousMultilinearCurryFin1 ℝ ℂ ℂ q.2.2
  let D := fderiv ℝ Φ (q.1, q.2.1)
  let y := D.inverse (Jt (Φ (q.1, q.2.1)) (D (1, P 1)))
  y.2 - P y.1

/-- The weighted 1-jet `(g z, w z • Dg z)` of `g = w • graphDbarPoint Φ Jt (·, v ·, Dv ·)`,
`w = cylWeight Γ₀`, computed by the chain rule from `(v z, Dv z, D²v z) = (b, P, Q)`. -/
def graphDbarJet (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (Γ₀ : Finset ℂ) (z b : ℂ)
    (P : ℂ [×1]→L[ℝ] ℂ) (Q : ℂ [×2]→L[ℝ] ℂ) : ℂ × (ℂ [×1]→L[ℝ] ℂ) :=
  let Q1 := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => ℂ) ℂ Q
  let P1 := continuousMultilinearCurryFin1 ℝ ℂ ℂ P
  let G := graphDbarPoint Φ Jt (z, b, P)
  let DG := (fderiv ℝ (graphDbarPoint Φ Jt) (z, b, P)).comp
    ((ContinuousLinearMap.id ℝ ℂ).prod (P1.prod Q1))
  (cylWeight Γ₀ z • G, cylWeight Γ₀ z • (continuousMultilinearCurryFin1 ℝ ℂ ℂ).symm
    ((fderiv ℝ (cylWeight Γ₀) z).smulRight G + cylWeight Γ₀ z • DG))

/-- The graph Cauchy–Riemann map on weighted 2-jets `(v, Pw, Qw) = (v, w Dv, w² D²v)`. -/
def graphDbarMap (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (Γ₀ : Finset ℂ)
    (x : CylJet2 Γ₀) : CylJet1 Γ₀ :=
  let j := fun z => graphDbarJet Φ Jt Γ₀ z (x.1 z) ((cylWeight Γ₀ z)⁻¹ • x.2.1 z)
    (((cylWeight Γ₀ z)⁻¹) ^ 2 • x.2.2 z)
  (cylLpOrZero Γ₀ fun z => (j z).1, cylLpOrZero Γ₀ fun z => (j z).2)

open Classical in
/-- The graph Cauchy–Riemann operator `Λ × cylW2p Γ₀ → cylW1p Γ₀` of the chart `Φ` for the
family `q ↦ J̃_q = Jtilde H (J q)` (`0` where the value is not in `cylW1p Γ₀`). -/
def graphDbarOp (H : V 1 → ℝ) {Λ : Type*} (J : Λ → V 1 → V 1 →L[ℝ] V 1) (Φ : ℂ × ℂ → V 1)
    (Γ₀ : Finset ℂ) (q : Λ × cylW2p Γ₀) : cylW1p Γ₀ :=
  if h : graphDbarMap Φ (Jtilde H (J q.1)) Γ₀ q.2 ∈ cylW1p Γ₀ then ⟨_, h⟩ else 0

/-- `Φ : ℂ × ℂ → V 1` is a graph chart of width `c > 0` around the punctured disk `(Γ₀, u₀)`:
for some `R > 1`,
* `Φ` is smooth on `(B_R \ Γ₀) × B_c`, avoids `0` there, and its derivative is bijective there;
* `Φ (z, 0) = u₀ z` on the closed unit disk minus `Γ₀`;
* for `z` on the unit circle and real `b` with `|b| < c`, `Φ (z, b) ∈ e(B_ρ)`;
* at each `w ∈ Γ₀`, for some `T > 0` and some smooth `Ψ₀ : ℝ × ℂ → ℝ × V 1`, `1`-periodic in its
  first variable, the map `(s, t, b) ↦ (-T s, 0) + Ψ₀ (t, b)` has injective derivative for
  `|b| ≤ c`, and `(s, t, b) ↦ symplCoord H (Φ (cylEndAt w s t, b))` minus it tends to `0` in `C^∞`,
  uniformly in `t` and `b ∈ B_c`, as `s → ∞`. -/
def IsGraphChart (H : V 1 → ℝ) (e : ℂ → V 1) (ρ : ℝ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (c : ℝ)
    (Φ : ℂ × ℂ → V 1) : Prop :=
  0 < c ∧ ∃ R : ℝ, 1 < R ∧
    ContDiffOn ℝ ∞ Φ ((ball (0 : ℂ) R \ (Γ₀ : Set ℂ)) ×ˢ ball (0 : ℂ) c) ∧
    (∀ z ∈ ball (0 : ℂ) R \ (Γ₀ : Set ℂ), ∀ b ∈ ball (0 : ℂ) c,
      Φ (z, b) ≠ 0 ∧ Function.Bijective (fderiv ℝ Φ (z, b))) ∧
    (∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), Φ (z, 0) = u₀ z) ∧
    (∀ t b : ℝ, |b| < c → Φ (ccwLoop 1 t, (b : ℂ)) ∈ e '' ball 0 ρ) ∧
    ∀ w ∈ Γ₀, ∃ (T : ℝ) (Ψ₀ : ℝ × ℂ → ℝ × V 1), 0 < T ∧ ContDiff ℝ ∞ Ψ₀ ∧
      (∀ t : ℝ, ∀ b : ℂ, Ψ₀ (t + 1, b) = Ψ₀ (t, b)) ∧
      (∀ t : ℝ, ∀ b ∈ closedBall (0 : ℂ) c,
        Function.Injective (fderiv ℝ (fun q : ℝ × ℝ × ℂ =>
          ((-(T * q.1), (0 : V 1)) + Ψ₀ (q.2.1, q.2.2) : ℝ × V 1)) (0, t, b))) ∧
      ∀ k : ℕ, ∀ ε > (0 : ℝ), ∃ S : ℝ, ∀ s ≥ S, ∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c,
        ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ × ℂ =>
          symplCoord H (Φ (cylEndAt w q.1 q.2.1, q.2.2)) -
            (((-(T * q.1), (0 : V 1)) + Ψ₀ (q.2.1, q.2.2) : ℝ × V 1))) (s, t, b)‖ < ε

end

end FiniteEnergyPlane


