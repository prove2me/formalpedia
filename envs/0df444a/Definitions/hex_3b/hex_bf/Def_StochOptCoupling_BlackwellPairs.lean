-- Prove2me | Definitions.hex_3b.hex_bf.Def_StochOptCoupling_BlackwellPairs
-- name    : StochOptCoupling_BlackwellPairs
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:39.8732+00:00
-- url     : https://prove2.me/theorems/3bbfe00f-8626-5b74-8de5-b7c675bc97df
-- title:
--   Section 4: regular pairs, value and information descriptions, Blackwell consistency, Ψ, Φ, composition-closure, Blackwell invariance and one-shot sufficiency
-- statement:
--   Let $X$ be a compact Polish space (in the paper $X=\Delta(\Omega)$). $C_0$ is the set of bounded lower semicontinuous functions on $X$, and $\mathcal P_0$ the set of measurable Markov kernels on $X$. For a set of kernels $\mathcal P$, write $\mathcal P_x=\{P(\cdot\mid x):P\in\mathcal P\}$.
--
--   - $\mathcal P$ is **rectangular** if a kernel $P\in\mathcal P_0$ with $P(\cdot\mid x)\in\mathcal P_x$ for all $x$ belongs to $\mathcal P$. It has a **closed graph** if $\{(x,\eta):\eta\in\mathcal P_x\}$ is closed in $X\times\Delta(X)$. It is **convex** if $x\mapsto tP(\cdot\mid x)+(1-t)Q(\cdot\mid x)$ lies in $\mathcal P$ whenever $P,Q\in\mathcal P$ and $t\in[0,1]$.
--   - $(C,\mathcal P)$ is **regular** (p. 23) if two conditions hold. First, $C\subseteq C_0$ is a convex cone that contains the constants, has $C\cap C(X)$ sup-norm closed, admits continuous approximations from below (each $g\in C$ is the limit of a nondecreasing sequence in $C\cap C(X)$), and is closed under bounded increasing pointwise limits. Second, $\mathcal P\subseteq\mathcal P_0$ has a closed graph, contains the identity kernel, and is convex and rectangular.
--   - **Value description:** $\mu\preceq_C\nu$ iff $\int g\,d\mu\le\int g\,d\nu$ for all $g\in C$. **Information description:** $\mu\preceq^{\mathcal P}\nu$ iff $\nu=P*\mu$ for some $P\in\mathcal P$.
--   - A relation $\preceq$ on $\Delta(X)$ is **Blackwell-consistent** if $\preceq_C=\preceq=\preceq^{\mathcal P}$ for some regular pair, called a consistent pair. A pair $(C,\mathcal P)$ is Blackwell-consistent if $\preceq_C=\preceq^{\mathcal P}$. $C$ is **max-closed** if $\max\{g_1,g_2\}\in C$ for $g_1,g_2\in C$.
--   - $\Psi(C)=\{P\in\mathcal P_0:g*P\ge g\ \forall g\in C\}$ and $\Phi(\mathcal P)=\{g\in C_0:g*P\ge g\ \forall P\in\mathcal P\}$, where $(g*P)(x)=\int g(y)P(dy\mid x)$.
--   - $\mathcal P$ is **composition-closed** if $P_1\circ P_2\in\mathcal P$ for $P_1,P_2\in\mathcal P$, where $(P_1\circ P_2)(A\mid x)=\int P_1(A\mid y)P_2(dy\mid x)$. $(C,\mathcal P)$ is **Blackwell-invariant** if $\Psi(C)=\mathcal P$ and $\Phi(\mathcal P)=C$.
--   - $\mathcal P$ is **one-shot sufficient** if, for every bounded upper semicontinuous $f$ and every $x$, $\sup_{P\in\mathcal P}\int f\,dP(\cdot\mid x)=\sup_{P\in\mathcal P\otimes\mathcal P}\int f\,dP(\cdot\mid x)$, where $\mathcal P\otimes\mathcal P=\{P_1\circ P_2:P_1,P_2\in\mathcal P\}$.
--
--   **Formalization Note.** In the Lean code the kernel set is named `Ps`. The paper's "for all $f$" in one-shot sufficiency is read as every bounded upper semicontinuous $f$, the objective class of Section 2.
-- source:
--   Frank Yang and Kai Hao Yang, Stochastic Optimization and Coupling, arXiv:2603.11448v1, Section 4, pp. 23-26, p. 23 (PDF 23)

import Mathlib
import Definitions.hex_a4.hex_b8.Def_StochOptCoupling_Primitives

open MeasureTheory ProbabilityTheory Filter Topology

namespace StochOptCoupling

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- `C` admits continuous approximations from below (Section 4, p. 23): every `g ∈ C` is the
pointwise limit of a nondecreasing sequence in `C ∩ C(X)`. -/
def AdmitsContApproxBelow (C : Set (X → ℝ)) : Prop :=
  ∀ g ∈ C, ∃ u : ℕ → X → ℝ, (∀ n, u n ∈ C ∧ Continuous (u n)) ∧ Monotone u ∧
    ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (g x))

/-- The `C`-half of regularity in Section 4 (p. 23): `C ⊆ C₀` (bounded lower semicontinuous
functions) is a convex cone, `C ∩ C(X)` is sup-norm closed, `C` contains all constants, admits
continuous approximations from below, and is closed under bounded increasing pointwise limits. -/
structure IsRegularCone (C : Set (X → ℝ)) : Prop where
  bddLSC : ∀ g ∈ C, IsBddLSC g
  add_mem : ∀ g ∈ C, ∀ h ∈ C, g + h ∈ C
  smul_mem : ∀ g ∈ C, ∀ c : ℝ, 0 ≤ c → c • g ∈ C
  closed_cont : ∀ (u : ℕ → X → ℝ) (g : X → ℝ), (∀ n, u n ∈ C ∧ Continuous (u n)) →
    TendstoUniformly u g atTop → g ∈ C
  const_mem : ∀ c : ℝ, (fun _ => c) ∈ C
  approx_below : AdmitsContApproxBelow C
  closed_inc : ∀ (u : ℕ → X → ℝ) (g : X → ℝ), (∀ n, u n ∈ C) → Monotone u →
    (∃ B : ℝ, ∀ x, |g x| ≤ B) → (∀ x, Tendsto (fun n => u n x) atTop (𝓝 (g x))) → g ∈ C

/-- Max-closure (p. 24): `max g₁ g₂ ∈ C` for all `g₁, g₂ ∈ C`. -/
def MaxClosed (C : Set (X → ℝ)) : Prop :=
  ∀ g₁ ∈ C, ∀ g₂ ∈ C, (fun x => max (g₁ x) (g₂ x)) ∈ C

/-- `𝒫_x = {P(·|x) : P ∈ Ps}` (p. 23). -/
def kernelSection (Ps : Set (Kernel X X)) (x : X) : Set (Measure X) :=
  (fun P : Kernel X X => P x) '' Ps

/-- `Ps` is rectangular (p. 23): a measurable Markov kernel `P` belongs to `Ps` whenever
`P(·|x) ∈ 𝒫_x` for all `x`. -/
def IsRectangular (Ps : Set (Kernel X X)) : Prop :=
  ∀ P : Kernel X X, IsMarkovKernel P → (∀ x, P x ∈ kernelSection Ps x) → P ∈ Ps

/-- `Ps` has a closed graph (footnote 10, p. 23): `{(x, η) : η ∈ 𝒫_x}` is closed in `X × Δ(X)`. -/
def HasClosedGraph [OpensMeasurableSpace X] (Ps : Set (Kernel X X)) : Prop :=
  IsClosed {q : X × ProbabilityMeasure X | (q.2 : Measure X) ∈ kernelSection Ps q.1}

/-- `Ps` is convex: for `P, Q ∈ Ps` and `t ∈ [0,1]`, the kernel `x ↦ t P(·|x) + (1 - t) Q(·|x)`
belongs to `Ps`. -/
def KernelSetConvex (Ps : Set (Kernel X X)) : Prop :=
  ∀ P ∈ Ps, ∀ Q ∈ Ps, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ R : Kernel X X,
    (∀ x, R x = ENNReal.ofReal t • P x + ENNReal.ofReal (1 - t) • Q x) → R ∈ Ps

/-- The `Ps`-half of regularity (p. 23): `Ps ⊆ P₀` (measurable Markov kernels) has a closed graph,
contains the identity kernel, and is convex and rectangular. -/
structure IsRegularKernelSet [OpensMeasurableSpace X] (Ps : Set (Kernel X X)) : Prop where
  markov : ∀ P ∈ Ps, IsMarkovKernel P
  closedGraph : HasClosedGraph Ps
  id_mem : Kernel.id ∈ Ps
  convex : KernelSetConvex Ps
  rect : IsRectangular Ps

/-- A regular pair `(C, Ps)` (p. 23). -/
def IsRegularPair [OpensMeasurableSpace X] (C : Set (X → ℝ)) (Ps : Set (Kernel X X)) : Prop :=
  IsRegularCone C ∧ IsRegularKernelSet Ps

/-- The value description (p. 24): `μ ⪯_C ν` iff `∫ g dν ≥ ∫ g dμ` for all `g ∈ C`. -/
def ValueLE (C : Set (X → ℝ)) (μ ν : ProbabilityMeasure X) : Prop :=
  ∀ g ∈ C, ∫ x, g x ∂(μ : Measure X) ≤ ∫ x, g x ∂(ν : Measure X)

/-- The information description (p. 24): `μ ⪯^Ps ν` iff `ν = P ∗ μ` for some `P ∈ Ps`. -/
def InfoLE (Ps : Set (Kernel X X)) (μ ν : ProbabilityMeasure X) : Prop :=
  ∃ P ∈ Ps, (ν : Measure X) = P ∘ₘ (μ : Measure X)

/-- `(C, Ps)` is a consistent pair for the order `R` on `Δ(X)` (p. 24): `(C, Ps)` is regular and
`⪯_C = R = ⪯^Ps`. -/
def IsConsistentPairFor [OpensMeasurableSpace X]
    (R : ProbabilityMeasure X → ProbabilityMeasure X → Prop)
    (C : Set (X → ℝ)) (Ps : Set (Kernel X X)) : Prop :=
  IsRegularPair C Ps ∧ (∀ μ ν, ValueLE C μ ν ↔ R μ ν) ∧ (∀ μ ν, R μ ν ↔ InfoLE Ps μ ν)

/-- An order `R` on `Δ(X)` is Blackwell-consistent (p. 24): it has a (regular) consistent pair. -/
def IsBlackwellConsistent [OpensMeasurableSpace X]
    (R : ProbabilityMeasure X → ProbabilityMeasure X → Prop) : Prop :=
  ∃ (C : Set (X → ℝ)) (Ps : Set (Kernel X X)), IsConsistentPairFor R C Ps

/-- The pair `(C, Ps)` is Blackwell-consistent (Theorem 3 (a), p. 26): `⪯_C = ⪯^Ps`. -/
def IsBlackwellConsistentPair (C : Set (X → ℝ)) (Ps : Set (Kernel X X)) : Prop :=
  ∀ μ ν, ValueLE C μ ν ↔ InfoLE Ps μ ν

/-- Improving kernels (p. 25): `Ψ(C) = {P ∈ P₀ : g ∗ P ≥ g for all g ∈ C}`, where
`(g ∗ P)(x) = ∫ g(y) P(dy | x)`. -/
def Psi (C : Set (X → ℝ)) : Set (Kernel X X) :=
  {P | IsMarkovKernel P ∧ ∀ g ∈ C, ∀ x, g x ≤ ∫ y, g y ∂(P x)}

/-- Improving utilities (p. 25): `Φ(Ps) = {g ∈ C₀ : g ∗ P ≥ g for all P ∈ Ps}`. -/
def Phi (Ps : Set (Kernel X X)) : Set (X → ℝ) :=
  {g | IsBddLSC g ∧ ∀ P ∈ Ps, ∀ x, g x ≤ ∫ y, g y ∂(P x)}

/-- Composition-closure (p. 25): `P₁ ∘ P₂ ∈ Ps` for all `P₁, P₂ ∈ Ps`, where
`(P₁ ∘ P₂)(A | x) = ∫ P₁(A | y) P₂(dy | x)` (first `P₂`, then `P₁`; Mathlib's `P₁ ∘ₖ P₂`). -/
def CompositionClosed (Ps : Set (Kernel X X)) : Prop :=
  ∀ P₁ ∈ Ps, ∀ P₂ ∈ Ps, P₁ ∘ₖ P₂ ∈ Ps

/-- Blackwell invariance (p. 26): `Ψ(C) = Ps` and `Φ(Ps) = C`. -/
def BlackwellInvariant (C : Set (X → ℝ)) (Ps : Set (Kernel X X)) : Prop :=
  Psi C = Ps ∧ Phi Ps = C

/-- `Ps ⊗ Ps = {P₁ ∘ P₂ : P₁, P₂ ∈ Ps}` (p. 26). -/
def twiceComp (Ps : Set (Kernel X X)) : Set (Kernel X X) :=
  {Q | ∃ P₁ ∈ Ps, ∃ P₂ ∈ Ps, Q = P₁ ∘ₖ P₂}

/-- One-shot sufficiency (p. 26): for every bounded upper semicontinuous `f` and every `x`,
`sup_{P ∈ Ps} ∫ f(y) P(dy|x) = sup_{P ∈ Ps ⊗ Ps} ∫ f(y) P(dy|x)`. -/
def OneShotSufficient (Ps : Set (Kernel X X)) : Prop :=
  ∀ f : X → ℝ, IsBddUSC f → ∀ x : X,
    sSup ((fun P : Kernel X X => ∫ y, f y ∂(P x)) '' Ps) =
      sSup ((fun P : Kernel X X => ∫ y, f y ∂(P x)) '' twiceComp Ps)

end StochOptCoupling


