-- Prove2me | Definitions.hex_9e.hex_c8.Def_FiniteEnergyPlane_DiskSobolevJets
-- name    : FiniteEnergyPlane_DiskSobolevJets
-- status  : Definition
-- author  : @Mazecto
-- created : 2026-12-06T17:58:48.643767+00:00
-- url     : https://prove2.me/theorems/9ec835c1-bc9d-57ad-a2d5-5b353fa809b5
-- title:
--   Sobolev jets on the unit disk and the Cauchy–Riemann operator in a boundary chart
-- statement:
--   Let $D\subset\mathbb{C}$ be the open unit disk with Lebesgue measure, $\bar D$ the closed unit disk and $V=\mathbb{R}^4$.
--
--   * $L^4(D;X)$ (`DiskLp X`) is the space of $L^4$ classes on $D$ with values in a normed space $X$; for a map $f:\mathbb{C}\to X$, `diskLpOrZero f` is its class if $f\in L^4(D)$ and $0$ otherwise.
--   * For $v:\mathbb{C}\to V$, the 2-jet `diskJet2 v` is $(v,Dv,D^2v)\in L^4(D;V)\times L^4(D;\mathcal{L}^1(\mathbb{C},V))\times L^4(D;\mathcal{L}^2(\mathbb{C},V))$ (`DiskJet2`), with $D^jv$ the $j$-th Fréchet derivative as a continuous multilinear map and each entry taken by `diskLpOrZero`; the 1-jet `diskJet1 g` is $(g,Dg)$ (`DiskJet1`).
--   * Given $e:\mathbb{C}\to V$ and $c_0:\mathbb{R}\to\mathbb{C}$, `diskTangentSections e c₀` is the set of maps $v$ smooth on $\bar D$ with $v(e^{2\pi it})\in\operatorname{range}De(c_0(t))$ for all $t$.
--   * $W^{2,4}_T$ (`diskW2p e c₀`) is the closure in `DiskJet2` of the linear span of the 2-jets of these sections, and $W^{1,4}$ (`diskW1p`) is the closure in `DiskJet1` of the span of the 1-jets of the maps smooth on $\bar D$. These are closed subspaces of a product of $L^4$ spaces, so they are Banach spaces.
--   * For $\Phi:\mathbb{C}\times V\to V$ and a field $J$ of linear maps of $V$, `chartDbarPoint Φ J (z, w, P)` is $\partial_su+J(u)\partial_tu$ at $z$ for $u=\Phi(\cdot,v(\cdot))$ with $v(z)=w$ and $Dv(z)=P$, namely $D_z\Phi(z,w)1+D_w\Phi(z,w)P1+J(\Phi(z,w))\big(D_z\Phi(z,w)i+D_w\Phi(z,w)Pi\big)$; `chartDbarJet` adds its chain-rule derivative in $z$ given $D^2v(z)=Q$.
--   * `chartDbarMap Φ J` sends an $L^4$ 2-jet $(w,P,Q)$ to the $L^4$ classes of $z\mapsto$ `chartDbarJet Φ J z (w z) (P z) (Q z)`, and `chartDbarOp e c₀ Φ J` is its restriction $W^{2,4}_T\to W^{1,4}$, with value $0$ at the jets whose image is not in $W^{1,4}$.
--
--   Role: the Banach spaces and the nonlinear Cauchy–Riemann operator, written in a chart $\Phi$ around a holomorphic disk with totally real boundary condition, used for one-parameter families of holomorphic disks with boundary on a surface (Hofer 1993, Theorem 17).
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 3, Theorem 17

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Normed.Module.Multilinear.Curry

/-!
# Sobolev jets on the unit disk and the chart Cauchy–Riemann operator

For maps `ℂ → V 1` on the unit disk (`V 1 = ℝ⁴`), with Lebesgue measure on the open disk:
* `DiskLp X`: `L⁴` on the open unit disk with values in `X`.
* `diskJet2 v = (v, Dv, D²v)` and `diskJet1 g = (g, Dg)`, as `L⁴` classes (`0` if not in `L⁴`).
* `diskW2p e c₀`: closure in `L⁴`-jets of the 2-jets of maps smooth on the closed disk whose
  boundary values `v (e^{2πit})` lie in `range De(c₀ t)` (the space `W^{2,4}_T`).
* `diskW1p`: closure of the 1-jets of maps smooth on the closed disk (the space `W^{1,4}`).
* `chartDbarPoint Φ J (z, w, P) = ∂ₛ + J ∂ₜ` of `z ↦ Φ(z, v z)` at `z`, with `v z = w`, `Dv z = P`.
* `chartDbarOp`: the induced operator `W^{2,4}_T → W^{1,4}` (`0` outside `W^{1,4}`).
-/

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal

noncomputable section

instance fact_one_le_four_ennreal_disk : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Lebesgue measure on the open unit disk. -/
abbrev diskMeasure : Measure ℂ := volume.restrict (ball (0 : ℂ) 1)

/-- `L⁴` of the open unit disk with values in `X`. -/
abbrev DiskLp (X : Type*) [NormedAddCommGroup X] := Lp X 4 diskMeasure

open Classical in
/-- The class of `f` in `L⁴` of the unit disk, or `0` if `f ∉ L⁴`. -/
def diskLpOrZero {X : Type*} [NormedAddCommGroup X] (f : ℂ → X) : DiskLp X :=
  if h : MemLp f 4 diskMeasure then h.toLp f else 0

/-- `L⁴` 2-jets `(v, Dv, D²v)` of maps `ℂ → V 1`. -/
abbrev DiskJet2 := DiskLp (V 1) × DiskLp (ℂ [×1]→L[ℝ] V 1) × DiskLp (ℂ [×2]→L[ℝ] V 1)

/-- `L⁴` 1-jets `(g, Dg)` of maps `ℂ → V 1`. -/
abbrev DiskJet1 := DiskLp (V 1) × DiskLp (ℂ [×1]→L[ℝ] V 1)

/-- The `L⁴` 2-jet of `v`. -/
def diskJet2 (v : ℂ → V 1) : DiskJet2 :=
  (diskLpOrZero v, diskLpOrZero (iteratedFDeriv ℝ 1 v), diskLpOrZero (iteratedFDeriv ℝ 2 v))

/-- The `L⁴` 1-jet of `g`. -/
def diskJet1 (g : ℂ → V 1) : DiskJet1 :=
  (diskLpOrZero g, diskLpOrZero (iteratedFDeriv ℝ 1 g))

/-- Maps smooth on the closed unit disk whose value at `e^{2πit}` lies in `range De(c₀ t)`. -/
def diskTangentSections (e : ℂ → V 1) (c₀ : ℝ → ℂ) : Set (ℂ → V 1) :=
  {v | ContDiffOn ℝ ∞ v (closedBall 0 1) ∧ ∀ t, v (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))}

/-- `W^{2,4}_T`: the closure of the 2-jets of `diskTangentSections e c₀`. -/
def diskW2p (e : ℂ → V 1) (c₀ : ℝ → ℂ) : Submodule ℝ DiskJet2 :=
  (Submodule.span ℝ (diskJet2 '' diskTangentSections e c₀)).topologicalClosure

/-- `W^{1,4}`: the closure of the 1-jets of maps smooth on the closed unit disk. -/
def diskW1p : Submodule ℝ DiskJet1 :=
  (Submodule.span ℝ (diskJet1 '' {g | ContDiffOn ℝ ∞ g (closedBall 0 1)})).topologicalClosure

/-- `∂ₛu + J(u) ∂ₜu` at `z` for `u = Φ(·, v ·)`, where `v z = w` and `Dv z = P`. -/
def chartDbarPoint (Φ : ℂ × V 1 → V 1) (J : V 1 → V 1 →L[ℝ] V 1)
    (q : ℂ × V 1 × (ℂ [×1]→L[ℝ] V 1)) : V 1 :=
  let P := continuousMultilinearCurryFin1 ℝ ℂ (V 1) q.2.2
  let Dz := fderiv ℝ (fun z => Φ (z, q.2.1)) q.1
  let Dw := fderiv ℝ (fun w => Φ (q.1, w)) q.2.1
  Dz 1 + Dw (P 1) + J (Φ (q.1, q.2.1)) (Dz Complex.I + Dw (P Complex.I))

/-- The 1-jet of `z ↦ chartDbarPoint Φ J (z, v z, Dv z)`, computed from a 2-jet
`(w, P, Q) = (v z, Dv z, D²v z)` by the chain rule. -/
def chartDbarJet (Φ : ℂ × V 1 → V 1) (J : V 1 → V 1 →L[ℝ] V 1)
    (z : ℂ) (w : V 1) (P : ℂ [×1]→L[ℝ] V 1) (Q : ℂ [×2]→L[ℝ] V 1) :
    V 1 × (ℂ [×1]→L[ℝ] V 1) :=
  let Q1 := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => ℂ) (V 1) Q
  let P1 := continuousMultilinearCurryFin1 ℝ ℂ (V 1) P
  (chartDbarPoint Φ J (z, w, P),
    (continuousMultilinearCurryFin1 ℝ ℂ (V 1)).symm
      ((fderiv ℝ (chartDbarPoint Φ J) (z, w, P)).comp
        ((ContinuousLinearMap.id ℝ ℂ).prod (P1.prod Q1))))

/-- The chart Cauchy–Riemann operator on `L⁴` 2-jets. -/
def chartDbarMap (Φ : ℂ × V 1 → V 1) (J : V 1 → V 1 →L[ℝ] V 1) (x : DiskJet2) : DiskJet1 :=
  (diskLpOrZero fun z => (chartDbarJet Φ J z (x.1 z) (x.2.1 z) (x.2.2 z)).1,
    diskLpOrZero fun z => (chartDbarJet Φ J z (x.1 z) (x.2.1 z) (x.2.2 z)).2)

open Classical in
/-- The chart Cauchy–Riemann operator `W^{2,4}_T → W^{1,4}` (`0` where the value is not in
`W^{1,4}`). -/
def chartDbarOp (e : ℂ → V 1) (c₀ : ℝ → ℂ) (Φ : ℂ × V 1 → V 1) (J : V 1 → V 1 →L[ℝ] V 1)
    (x : diskW2p e c₀) : diskW1p :=
  if h : chartDbarMap Φ J x ∈ diskW1p then ⟨_, h⟩ else 0

end

end FiniteEnergyPlane


