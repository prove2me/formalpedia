-- Prove2me | Definitions.hex_59.hex_d1.Def_QFTLocalOps_Spacetime
-- name    : QFTLocalOps_Spacetime
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:34:08.956538+00:00
-- url     : https://prove2.me/theorems/59d1ffc8-43e8-5ca8-8200-bf950e69e9a2
-- title:
--   Globally hyperbolic spacetimes, causal sets $J^\pm,N^\pm,D^\pm$, regions, test functions
-- statement:
--   A **spacetime** is an oriented, time-oriented, smooth, Hausdorff, paracompact, nonempty manifold with finitely many connected components and a Lorentzian metric, with no closed timelike curves and with compact causal hull $J^+(K)\cap J^-(K)$ of every compact $K$ (global hyperbolicity).
--
--   For $S\subset M$: $J^\pm(S)$ the causal future/past; $N^\pm(S)$ the points reached from $S$ by a future/past-directed causal but not timelike relation; $S^\pm=M\setminus J^\mp(S)$ the out/in-regions; $S^\perp=M\setminus J(S)$; $S\perp S'$ iff $S\subset S'^\perp$; $S\prec S'$ iff $J^+(S')\cap J^-(S)=\emptyset$; the total future/past $S^\vee,S^\wedge$; $D^+(S)$ ($D^-(S)$) the points every past- (future-)inextendible causal curve from which meets $S$; the causal hull; **regions** (nonempty, open, causally convex, finitely many components); regular compacts; test functions $C_0^\infty(M)$ and their topology; Minkowski spacetimes.
--
--   **Formalization Note** The Lorentzian metric is the published `WallGSL.LorentzianMetric`, signature $(-,+,\dots,+)$, the negative of the paper's convention.
-- source:
--   J. Mandrysch, R. Simmons, M. Navascués, Causality and realizability of local operations in quantum field theory, arXiv:2607.12976v2, pp. 4-5, Section II A and footnote 2

import Mathlib
import Definitions.hex_aa.hex_ae.Def_WallGSL_Spacetime

open scoped Manifold Topology ContDiff
open Set Filter

namespace QFTLocalOps

/-! # Spacetime and local regions (arXiv:2607.12976v2, Section II A, pp. 4-5, footnote 2)

A spacetime is an oriented and time-oriented smooth paracompact nonempty (Hausdorff) manifold
with finitely many connected components, carrying a Lorentzian metric, which is globally
hyperbolic: no closed timelike curves, and the causal hull of every compact set is compact.

The Lorentzian metric and its time orientation are the published platform definition
`WallGSL.LorentzianMetric` (manifold modelled on a finite-dimensional real inner product space
`E`; metric of signature `(-,+,…,+)`, i.e. the negative of the paper's `(+,-,…,-)` metric;
time orientation given by a continuous timelike vector field; causal relations `≤`, `≪` by
piecewise `C¹` future-directed causal/timelike curves). -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

variable (E M) in
/-- `M` is orientable: it admits an atlas (a family of charts of its maximal smooth atlas covering
`M`) whose transition maps have positive Jacobian determinant. -/
def IsOrientable : Prop :=
  ∃ A : Set (OpenPartialHomeomorph M E), A ⊆ atlas E M ∧ (∀ x, ∃ e ∈ A, x ∈ e.source) ∧
    ∀ e ∈ A, ∀ e' ∈ A, ∀ y ∈ (e.symm.trans e').source,
      0 < LinearMap.det (fderiv ℝ (e' ∘ e.symm) y : E →ₗ[ℝ] E)

variable (E M) in
/-- A globally hyperbolic spacetime (Section II A, footnote 2): an oriented, time-oriented,
smooth, Hausdorff, paracompact, nonempty manifold with finitely many connected components and a
Lorentzian metric, containing no closed timelike curves, such that the causal hull
`J⁺(K) ∩ J⁻(K)` of every compact `K` is compact. -/
structure Spacetime where
  /-- the time-oriented Lorentzian metric -/
  metric : WallGSL.LorentzianMetric E M
  t2 : T2Space M
  paracompact : ParacompactSpace M
  nonempty : Nonempty M
  finiteComponents : Finite (ConnectedComponents M)
  orientable : IsOrientable E M
  /-- no closed timelike curves -/
  noCTC : ∀ p : M, ¬ metric.ChronPrec p p
  /-- the causal hull of any compact set is compact -/
  compactHull : ∀ K : Set M, IsCompact K → IsCompact (metric.causalFuture K ∩ metric.causalPast K)

namespace Spacetime

variable (st : Spacetime E M)

/-- Causal future `J⁺(S)`. -/
def Jp (S : Set M) : Set M := st.metric.causalFuture S
/-- Causal past `J⁻(S)`. -/
def Jm (S : Set M) : Set M := st.metric.causalPast S
/-- `J(S) = J⁺(S) ∪ J⁻(S)`. -/
def J (S : Set M) : Set M := st.Jp S ∪ st.Jm S

/-- `N⁺(S)`: the points `x` reached from some `y ∈ S` by a future-directed light-like curve but
not by a timelike curve, i.e. `y ≤ x` and not `y ≪ x`. -/
def Np (S : Set M) : Set M :=
  {x | ∃ y ∈ S, st.metric.CausalPrec y x ∧ ¬ st.metric.ChronPrec y x}
/-- `N⁻(S)`, the time-reversed analogue of `N⁺(S)`. -/
def Nm (S : Set M) : Set M :=
  {x | ∃ y ∈ S, st.metric.CausalPrec x y ∧ ¬ st.metric.ChronPrec x y}
/-- `N(S) = N⁺(S) ∪ N⁻(S)`. -/
def N (S : Set M) : Set M := st.Np S ∪ st.Nm S

/-- The out-region `S⁺ := M ∖ J⁻(S)`. -/
def outR (S : Set M) : Set M := (st.Jm S)ᶜ
/-- The in-region `S⁻ := M ∖ J⁺(S)`. -/
def inR (S : Set M) : Set M := (st.Jp S)ᶜ
/-- The causal complement `S^⊥ = S⁺ ∩ S⁻ = M ∖ J(S)`. -/
def perp (S : Set M) : Set M := (st.J S)ᶜ

/-- `S` and `S'` are causally disconnected, `S ⊥ S'`: `S ⊆ S'^⊥`. -/
def Disj (S S' : Set M) : Prop := S ⊆ st.perp S'

/-- `S ≺ S'`: `J⁺(S') ∩ J⁻(S) = ∅`. -/
def Prec (S S' : Set M) : Prop := st.Jp S' ∩ st.Jm S = ∅

/-- The total future `S^∨`: the points in the causal future of every point of `S`. -/
def totalFuture (S : Set M) : Set M := {x | ∀ p ∈ S, st.metric.CausalPrec p x}
/-- The total past `S^∧`: the points in the causal past of every point of `S`. -/
def totalPast (S : Set M) : Set M := {x | ∀ p ∈ S, st.metric.CausalPrec x p}

/-- `S` is causally convex: every causal curve between two points of `S` stays in `S`
(equivalently, `x ≤ z ≤ y` with `x, y ∈ S` implies `z ∈ S`). -/
def IsCausallyConvex (S : Set M) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z, st.metric.CausalPrec x z → st.metric.CausalPrec z y → z ∈ S

/-- The causal hull `ch(S)`: the smallest causally convex set containing `S`. -/
def causalHull (S : Set M) : Set M := ⋂₀ {C | S ⊆ C ∧ st.IsCausallyConvex C}

/-- A region: a nonempty, open, causally convex set with finitely many connected components. -/
def IsRegion (R : Set M) : Prop :=
  R.Nonempty ∧ IsOpen R ∧ st.IsCausallyConvex R ∧ Finite (ConnectedComponents R)

/-- A bounded region: a region with compact closure. -/
def IsBoundedRegion (R : Set M) : Prop := st.IsRegion R ∧ IsCompact (closure R)

/-- `γ` restricted to `[a, b]` is a piecewise `C¹` future-directed causal curve: a finite
concatenation of `C¹` future-directed causal segments. -/
def IsPiecewiseCausalOn (γ : ℝ → M) (a b : ℝ) : Prop :=
  ∃ (n : ℕ) (t : Fin (n + 2) → ℝ), StrictMono t ∧ t 0 = a ∧ t (Fin.last _) = b ∧
    ∀ i : Fin (n + 1), st.metric.IsFutureCausalCurveOn γ (t i.castSucc) (t i.succ)

/-- `γ` is a past-inextendible causal curve starting at `x`: `γ(0) = x`, `γ` is a piecewise `C¹`
future-directed causal curve on every `[a, 0]` (so it runs to the past of `x` as the parameter
decreases), and it has no past endpoint. -/
def IsPastInextCausalFrom (γ : ℝ → M) (x : M) : Prop :=
  γ 0 = x ∧ (∀ a < 0, st.IsPiecewiseCausalOn γ a 0) ∧ ¬ ∃ p, Tendsto γ atBot (𝓝 p)

/-- `γ` is a future-inextendible causal curve starting at `x`. -/
def IsFutureInextCausalFrom (γ : ℝ → M) (x : M) : Prop :=
  γ 0 = x ∧ (∀ b > 0, st.IsPiecewiseCausalOn γ 0 b) ∧ ¬ ∃ p, Tendsto γ atTop (𝓝 p)

/-- The future Cauchy development `D⁺(S)`: points `x` such that every past-inextendible causal
curve starting at `x` meets `S`. -/
def Dp (S : Set M) : Set M :=
  {x | ∀ γ, st.IsPastInextCausalFrom γ x → ∃ t ≤ 0, γ t ∈ S}
/-- The past Cauchy development `D⁻(S)`. -/
def Dm (S : Set M) : Set M :=
  {x | ∀ γ, st.IsFutureInextCausalFrom γ x → ∃ t ≥ 0, γ t ∈ S}
/-- The Cauchy development `D(S) = D⁺(S) ∪ D⁻(S)`. -/
def D (S : Set M) : Set M := st.Dp S ∪ st.Dm S

end Spacetime

/-- A regular compact set: compact and the closure of an open set (equivalently, the closure of
its interior). -/
def IsRegularCompact (K : Set M) : Prop := IsCompact K ∧ closure (interior K) = K

variable (E M) in
/-- The test functions `C₀^∞(M)`: smooth, compactly supported, real-valued functions on `M`. -/
def testFun : Submodule ℝ (M → ℝ) where
  carrier := {f | ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f ∧ HasCompactSupport f}
  zero_mem' := ⟨contMDiff_const, HasCompactSupport.zero⟩
  add_mem' := fun ha hb => ⟨ha.1.add hb.1, ha.2.add hb.2⟩
  smul_mem' := fun c _ hf => ⟨((contDiff_const_smul (n := ∞) c).contMDiff).comp hf.1, hf.2.smul_left⟩

variable (E M) in
/-- The smooth real-valued functions `C^∞(M)`. -/
def smoothFun : Submodule ℝ (M → ℝ) where
  carrier := {f | ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f}
  zero_mem' := contMDiff_const
  add_mem' := fun ha hb => ha.add hb
  smul_mem' := fun c _ hf => ((contDiff_const_smul (n := ∞) c).contMDiff).comp hf

variable (E) in
/-- Convergence in the test-function topology: `f_i → g` along `l` if the supports eventually lie
in a fixed compact set and, in every chart of the atlas, every derivative of `f_i` converges to
that of `g` uniformly on every compact subset of the chart's target. -/
def TestTendsto {ι : Type*} (l : Filter ι) (f : ι → M → ℝ) (g : M → ℝ) : Prop :=
  (∃ K : Set M, IsCompact K ∧ ∀ᶠ i in l, tsupport (f i) ⊆ K) ∧
  ∀ e ∈ atlas E M, ∀ C : Set E, IsCompact C → C ⊆ e.target → ∀ n : ℕ,
    TendstoUniformlyOn (fun i y => iteratedFDeriv ℝ n (f i ∘ e.symm) y)
      (fun y => iteratedFDeriv ℝ n (g ∘ e.symm) y) l C

/-- The Minkowski form of signature `(-,+,…,+)` on `E` with unit timelike direction `u`:
`η_u(v, w) = ⟪v, w⟫ - 2⟪u, v⟫⟪u, w⟫`. -/
def minkowskiForm (u v w : E) : ℝ := inner ℝ v w - 2 * inner ℝ u v * inner ℝ u w

/-- `st` is (isometric to) Minkowski spacetime: there is a diffeomorphism `φ : M → E` and a unit
vector `u ∈ E` such that the metric is the pull-back of the flat Minkowski form `η_u`. -/
def Spacetime.IsMinkowski (st : Spacetime E M) : Prop :=
  ∃ (φ : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M E ∞) (u : E), ‖u‖ = 1 ∧
    ∀ (x : M) (v w : E), st.metric.g x v w =
      minkowskiForm u (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x w)

end QFTLocalOps


