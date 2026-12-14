-- Prove2me | Definitions.hex_2b.hex_68.Def_CosmicCensorship_Core
-- name    : CosmicCensorship_Core
-- status  : Definition
-- author  : @LG
-- created : 2026-12-14T17:16:51.00748+00:00
-- url     : https://prove2.me/theorems/2b682e5b-4787-5832-b9f8-d0da0490fb2f
-- title:
--   Weak cosmic censorship: initial data and spacetime machinery (verbatim)
-- statement:
--   Transplanted verbatim from the source: differential-geometry helpers (Christoffel, Ricci, scalar curvature, vacuum constraints), SmoothManifold3, VacuumInitialData, IsAsymptoticallyFlat, the C-infinity compact-open topology, SmoothLorentzianSpacetime, IsVacuum, TimeOrientation, causal curves, GloballyHyperbolicVacuumDev, IsMaximalGHD, and causal future/dependence. The 3+1 vacuum formulation of weak cosmic censorship.
-- source:
--   https://github.com/lefttosolve2/open-math-agents/blob/main/statements/wpc-weak-cosmic-censorship.lean

import Mathlib

namespace CosmicCensorship

open scoped Matrix BigOperators

noncomputable section

/-- Local coordinate model for 3-dimensional initial-data hypersurfaces. -/
abbrev E3 : Type := Fin 3 → ℝ

/-- Local coordinate model for (3+1)-dimensional spacetimes. -/
abbrev E4 : Type := Fin 4 → ℝ

/-- All smooth charts, including permissible asymptotic coordinate charts. -/
def smoothCharts (E M : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] : Set (OpenPartialHomeomorph M E) :=
  IsManifold.maximalAtlas (modelWithCornersSelf ℝ E) ⊤ M

/-- The standard 4-dimensional Minkowski metric matrix `diag(-1, 1, 1, 1)`. -/
def minkowskiMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-1, 1, 1, 1]

/-- A real `4 × 4` matrix has Lorentzian signature `(-, +, +, +)`. -/
def IsLorentzianMatrix (A : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  A.IsSymm ∧ ∃ P : Matrix (Fin 4) (Fin 4) ℝ, IsUnit P.det ∧ Pᵀ * A * P = minkowskiMatrix

/-- A real `3 × 3` matrix is symmetric positive-definite (Riemannian). -/
def IsRiemannianMatrix (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  A.IsSymm ∧ ∀ v : E3, v ≠ 0 → 0 < ∑ i : Fin 3, ∑ j : Fin 3, v i * A i j * v j

/-- Coordinate partial derivative `∂_i f(x)` on `Fin n → ℝ`. -/
def partialDeriv {n : ℕ} (f : (Fin n → ℝ) → ℝ) (i : Fin n) (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

/-- Jacobian matrix `(J_F(x))_{ij} = ∂_j F_i(x)` of a map `F : (Fin n → ℝ) → (Fin n → ℝ)`. -/
def jacobian {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => partialDeriv (fun y => F y i) j x

/-- Christoffel symbols `Γ^k_{ij}(x)` of a coordinate metric `g` on `Fin n → ℝ`. -/
def christoffel {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (k i j : Fin n) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin n,
    (g x)⁻¹ k l *
      (partialDeriv (fun y => g y j l) i x +
       partialDeriv (fun y => g y i l) j x -
       partialDeriv (fun y => g y i j) l x)

/-- Ricci curvature tensor `R_{ij}(x)` of a coordinate metric `g` on `Fin n → ℝ`. -/
def ricciTensor {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (i j : Fin n) : ℝ :=
  (∑ k : Fin n, partialDeriv (fun y => christoffel g y k i j) k x) -
  (∑ k : Fin n, partialDeriv (fun y => christoffel g y k i k) j x) +
  (∑ k : Fin n, ∑ l : Fin n, christoffel g x k k l * christoffel g x l i j) -
  (∑ k : Fin n, ∑ l : Fin n, christoffel g x k j l * christoffel g x l i k)

/-- Scalar curvature `R(x) = g^{ij}(x) R_{ij}(x)` of a coordinate metric `g`. -/
def scalarCurvature {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (g x)⁻¹ i j * ricciTensor g x i j

/-- Levi-Civita covariant derivative `∇_j K_{ki}(x)` of a `(0, 2)`-tensor `K` on `E3`. -/
def covariantDeriv3 (gbar K : E3 → Matrix (Fin 3) (Fin 3) ℝ)
    (x : E3) (j k i : Fin 3) : ℝ :=
  partialDeriv (fun y => K y k i) j x -
  (∑ l : Fin 3, christoffel gbar x l j k * K x l i) -
  (∑ l : Fin 3, christoffel gbar x l j i * K x k l)

/-- Trace `tr_{gbar}(K)(x) = gbar^{ij}(x) K_{ij}(x)` on `E3`. -/
def trace3 (gbar K : E3 → Matrix (Fin 3) (Fin 3) ℝ) (x : E3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, (gbar x)⁻¹ i j * K x i j

/-- Squared norm `|K|_{gbar}^2(x) = gbar^{ik} gbar^{jl} K_{ij} K_{kl}` on `E3`. -/
def normSq3 (gbar K : E3 → Matrix (Fin 3) (Fin 3) ℝ) (x : E3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
    (gbar x)⁻¹ i k * (gbar x)⁻¹ j l * K x i j * K x k l

/-- Vacuum Einstein constraint equations (Hamiltonian and momentum constraints) on `U ⊆ E3`. -/
def SatisfiesVacuumConstraints (gbar K : E3 → Matrix (Fin 3) (Fin 3) ℝ) (U : Set E3) : Prop :=
  ∀ x ∈ U,
    (scalarCurvature gbar x + (trace3 gbar K x) ^ 2 - normSq3 gbar K x = 0) ∧
    (∀ i : Fin 3,
      ∑ j : Fin 3, ∑ k : Fin 3,
        (gbar x)⁻¹ j k * (covariantDeriv3 gbar K x j k i - covariantDeriv3 gbar K x i j k) = 0)

/-- Connected Hausdorff second-countable smooth 3-manifold. -/
structure SmoothManifold3 where
  carrier : Type
  [top : TopologicalSpace carrier]
  [t2 : T2Space carrier]
  [secondCountable : SecondCountableTopology carrier]
  [connected : ConnectedSpace carrier]
  [charted : ChartedSpace E3 carrier]
  [smooth : IsManifold (modelWithCornersSelf ℝ E3) ⊤ carrier]

instance (M3 : SmoothManifold3) : TopologicalSpace M3.carrier := M3.top
instance (M3 : SmoothManifold3) : T2Space M3.carrier := M3.t2
instance (M3 : SmoothManifold3) : SecondCountableTopology M3.carrier := M3.secondCountable
instance (M3 : SmoothManifold3) : ConnectedSpace M3.carrier := M3.connected
instance (M3 : SmoothManifold3) : ChartedSpace E3 M3.carrier := M3.charted
instance (M3 : SmoothManifold3) : IsManifold (modelWithCornersSelf ℝ E3) ⊤ M3.carrier := M3.smooth

/-- Smooth vacuum Einstein initial data `(gbar, K)` on a fixed smooth 3-manifold `M3`. -/
structure VacuumInitialData (M3 : SmoothManifold3) where
  gbar : OpenPartialHomeomorph M3.carrier E3 → E3 → Matrix (Fin 3) (Fin 3) ℝ
  K : OpenPartialHomeomorph M3.carrier E3 → E3 → Matrix (Fin 3) (Fin 3) ℝ
  gbar_smooth : ∀ e ∈ smoothCharts E3 M3.carrier,
    ∀ i j : Fin 3, ContDiffOn ℝ ⊤ (fun x => gbar e x i j) e.target
  gbar_riem : ∀ e ∈ smoothCharts E3 M3.carrier, ∀ x ∈ e.target, IsRiemannianMatrix (gbar e x)
  K_smooth : ∀ e ∈ smoothCharts E3 M3.carrier,
    ∀ i j : Fin 3, ContDiffOn ℝ ⊤ (fun x => K e x i j) e.target
  K_symm : ∀ e ∈ smoothCharts E3 M3.carrier, ∀ x ∈ e.target, (K e x).IsSymm
  gbar_compat : ∀ e₁ ∈ smoothCharts E3 M3.carrier, ∀ e₂ ∈ smoothCharts E3 M3.carrier,
    ∀ p ∈ e₁.source ∩ e₂.source,
      let J := jacobian (fun x => e₂ (e₁.symm x)) (e₁ p)
      gbar e₁ (e₁ p) = Jᵀ * gbar e₂ (e₂ p) * J
  K_compat : ∀ e₁ ∈ smoothCharts E3 M3.carrier, ∀ e₂ ∈ smoothCharts E3 M3.carrier,
    ∀ p ∈ e₁.source ∩ e₂.source,
      let J := jacobian (fun x => e₂ (e₁.symm x)) (e₁ p)
      K e₁ (e₁ p) = Jᵀ * K e₂ (e₂ p) * J
  constraints : ∀ e ∈ smoothCharts E3 M3.carrier, SatisfiesVacuumConstraints (gbar e) (K e) e.target

/-- Euclidean radius in asymptotic coordinates. -/
def radius3 (x : E3) : ℝ :=
  Real.sqrt (∑ i : Fin 3, (x i) ^ 2)

/-- The complement of a compact core is a finite nonempty disjoint union of asymptotically
Euclidean ends. On each end, the metric and its first derivatives, and the second fundamental
form, satisfy the indicated decay estimates. -/
def IsAsymptoticallyFlat {M3 : SmoothManifold3} (d : VacuumInitialData M3) : Prop :=
  ∃ (C : Set M3.carrier) (_ : IsCompact C) (n : ℕ) (_ : 0 < n)
    (e : Fin n → OpenPartialHomeomorph M3.carrier E3) (R : Fin n → ℝ),
    Cᶜ = ⋃ i, (e i).source ∧
    (∀ i j, i ≠ j → Disjoint (e i).source (e j).source) ∧
    ∀ i, e i ∈ smoothCharts E3 M3.carrier ∧ 0 < R i ∧
      (e i).target = {x : E3 | R i < radius3 x} ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ (e i).target, ∀ j k l : Fin 3,
        |d.gbar (e i) x j k - (1 : Matrix (Fin 3) (Fin 3) ℝ) j k| ≤ M / radius3 x ∧
        |partialDeriv (fun y => d.gbar (e i) y j k) l x| ≤ M / radius3 x ^ 2 ∧
        |d.K (e i) x j k| ≤ M / radius3 x ^ 2

/-- Basic `C^m` compact-open neighborhood around `d₀` on a compact subset `Kset` of a chart. -/
def InitialDataBasicOpen {M3 : SmoothManifold3}
    (d₀ : VacuumInitialData M3) (e : OpenPartialHomeomorph M3.carrier E3)
    (Kset : Set E3) (m : ℕ) (ε : ℝ) : Set (VacuumInitialData M3) :=
  {d | ∀ x ∈ Kset, ∀ i j : Fin 3,
    ‖iteratedFDeriv ℝ m (fun y => d.gbar e y i j) x -
      iteratedFDeriv ℝ m (fun y => d₀.gbar e y i j) x‖ < ε ∧
    ‖iteratedFDeriv ℝ m (fun y => d.K e y i j) x -
      iteratedFDeriv ℝ m (fun y => d₀.K e y i j) x‖ < ε}

/-- Concrete `C^∞` compact-open topology on `VacuumInitialData M3`. -/
instance (M3 : SmoothManifold3) : TopologicalSpace (VacuumInitialData M3) :=
  TopologicalSpace.generateFrom
    {U | ∃ (d₀ : VacuumInitialData M3) (e : OpenPartialHomeomorph M3.carrier E3)
      (_ : e ∈ smoothCharts E3 M3.carrier) (Kset : Set E3) (_ : IsCompact Kset)
      (_ : Kset ⊆ e.target) (m : ℕ) (ε : ℝ) (_ : 0 < ε),
      U = InitialDataBasicOpen d₀ e Kset m ε}

/-- A connected, Hausdorff, second-countable smooth 4-manifold equipped with a smooth
chart-compatible Lorentzian metric tensor. -/
structure SmoothLorentzianSpacetime where
  carrier : Type
  [top : TopologicalSpace carrier]
  [t2 : T2Space carrier]
  [secondCountable : SecondCountableTopology carrier]
  [connected : ConnectedSpace carrier]
  [charted : ChartedSpace E4 carrier]
  [smooth : IsManifold (modelWithCornersSelf ℝ E4) ⊤ carrier]
  metric : OpenPartialHomeomorph carrier E4 → E4 → Matrix (Fin 4) (Fin 4) ℝ
  metric_smooth : ∀ e ∈ smoothCharts E4 carrier,
    ∀ i j : Fin 4, ContDiffOn ℝ ⊤ (fun x => metric e x i j) e.target
  lorentzian : ∀ e ∈ smoothCharts E4 carrier, ∀ x ∈ e.target, IsLorentzianMatrix (metric e x)
  compat : ∀ e₁ ∈ smoothCharts E4 carrier, ∀ e₂ ∈ smoothCharts E4 carrier,
    ∀ p ∈ e₁.source ∩ e₂.source,
      let J := jacobian (fun x => e₂ (e₁.symm x)) (e₁ p)
      metric e₁ (e₁ p) = Jᵀ * metric e₂ (e₂ p) * J

instance (S : SmoothLorentzianSpacetime) : TopologicalSpace S.carrier := S.top
instance (S : SmoothLorentzianSpacetime) : T2Space S.carrier := S.t2
instance (S : SmoothLorentzianSpacetime) : SecondCountableTopology S.carrier := S.secondCountable
instance (S : SmoothLorentzianSpacetime) : ConnectedSpace S.carrier := S.connected
instance (S : SmoothLorentzianSpacetime) : ChartedSpace E4 S.carrier := S.charted
instance (S : SmoothLorentzianSpacetime) :
    IsManifold (modelWithCornersSelf ℝ E4) ⊤ S.carrier := S.smooth

/-- Vacuum Einstein equations `Ric(g) = 0` in every coordinate chart. -/
def IsVacuum (S : SmoothLorentzianSpacetime) : Prop :=
  ∀ e ∈ smoothCharts E4 S.carrier, ∀ x ∈ e.target, ∀ i j : Fin 4, ricciTensor (S.metric e) x i j = 0

/-- A time orientation on `S`: a continuous, chart-compatible, nowhere-vanishing timelike
vector field `T` (`g(T, T) < 0`). -/
structure TimeOrientation (S : SmoothLorentzianSpacetime) where
  vec : OpenPartialHomeomorph S.carrier E4 → E4 → E4
  cont : ∀ e ∈ smoothCharts E4 S.carrier, ContinuousOn (vec e) e.target
  timelike : ∀ e ∈ smoothCharts E4 S.carrier, ∀ x ∈ e.target,
    ∑ i : Fin 4, ∑ j : Fin 4, vec e x i * S.metric e x i j * vec e x j < 0
  compat : ∀ e₁ ∈ smoothCharts E4 S.carrier, ∀ e₂ ∈ smoothCharts E4 S.carrier,
    ∀ p ∈ e₁.source ∩ e₂.source,
      vec e₂ (e₂ p) = jacobian (fun x => e₂ (e₁.symm x)) (e₁ p) *ᵥ vec e₁ (e₁ p)

/-- Coordinate evaluation of a bilinear form. -/
def metricPair {n : ℕ} (g : Matrix (Fin n) (Fin n) ℝ)
    (v w : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, v i * g i j * w j

/-- Future-directed causal curves are locally Lipschitz in charts. Their tangent exists almost
everywhere and is future-directed. With the timelike flag, its squared norm is strictly negative. -/
def IsFutureCurveOn (S : SmoothLorentzianSpacetime) (τ : TimeOrientation S)
    (timelike : Bool) (I : Set ℝ) (γ : ℝ → S.carrier) : Prop :=
  I.Nonempty ∧ Set.OrdConnected I ∧ ContinuousOn γ I ∧
  ∀ e ∈ smoothCharts E4 S.carrier,
    let J := I ∩ γ ⁻¹' e.source
    let c := fun t => e (γ t)
    LocallyLipschitzOn J c ∧
      ∀ᵐ t ∂(MeasureTheory.volume.restrict J),
        DifferentiableAt ℝ c t ∧
        let v := deriv c t
        let g := S.metric e (c t)
        metricPair g v (τ.vec e (c t)) < 0 ∧
          if timelike then metricPair g v v < 0 else metricPair g v v ≤ 0

/-- Approach the past endpoint of a parameter interval, including an endpoint at negative infinity. -/
def pastEnd (I : Set ℝ) : Filter ℝ := by
  classical
  exact if BddBelow I then nhdsWithin (sInf I) I else Filter.atBot ⊓ Filter.principal I

/-- Approach the future endpoint of a parameter interval, including an endpoint at positive infinity. -/
def futureEnd (I : Set ℝ) : Filter ℝ := by
  classical
  exact if BddAbove I then nhdsWithin (sSup I) I else Filter.atTop ⊓ Filter.principal I

/-- A causal curve without a past endpoint in the spacetime. Endpoint limits cover
reparameterizations onto an unbounded interval. -/
def IsPastInextendible (S : SmoothLorentzianSpacetime) (I : Set ℝ)
    (γ : ℝ → S.carrier) : Prop :=
  ¬ ∃ q : S.carrier, Filter.Tendsto γ (pastEnd I) (nhds q)

/-- A causal curve without a future endpoint in the spacetime. -/
def IsFutureInextendible (S : SmoothLorentzianSpacetime) (I : Set ℝ)
    (γ : ℝ → S.carrier) : Prop :=
  ¬ ∃ q : S.carrier, Filter.Tendsto γ (futureEnd I) (nhds q)

/-- Smooth, time-orientation-preserving isometric embedding of spacetimes. -/
def IsIsometricEmbedding (S₁ S₂ : SmoothLorentzianSpacetime)
    (τ₁ : TimeOrientation S₁) (τ₂ : TimeOrientation S₂)
    (φ : S₁.carrier → S₂.carrier) : Prop :=
  Function.Injective φ ∧
  IsOpen (Set.range φ) ∧
  ContMDiff (modelWithCornersSelf ℝ E4) (modelWithCornersSelf ℝ E4) ⊤ φ ∧
  ∀ e₁ ∈ smoothCharts E4 S₁.carrier, ∀ e₂ ∈ smoothCharts E4 S₂.carrier,
    ∀ p ∈ e₁.source, φ p ∈ e₂.source →
      let J := jacobian (fun x => e₂ (φ (e₁.symm x))) (e₁ p)
      let g₂ := S₂.metric e₂ (e₂ (φ p))
      IsUnit J.det ∧
      S₁.metric e₁ (e₁ p) = Jᵀ * g₂ * J ∧
      metricPair g₂ (J *ᵥ τ₁.vec e₁ (e₁ p)) (τ₂.vec e₂ (e₂ (φ p))) < 0

/-- The future unit normal to a spacelike hypersurface, in a spacetime chart.
The columns of J are the images of the spatial coordinate basis. -/
def IsFutureUnitNormal (g : Matrix (Fin 4) (Fin 4) ℝ) (time : E4)
    (J : Matrix (Fin 4) (Fin 3) ℝ) (T : E4) : Prop :=
  metricPair g T T = -1 ∧ metricPair g T time < 0 ∧
    ∀ i : Fin 3, metricPair g T (fun a => J a i) = 0

/-- Coordinate expression of the initial embedding in charts on the slice and spacetime. -/
def sliceCoords {M3 : SmoothManifold3} {S : SmoothLorentzianSpacetime}
    (ι : M3.carrier → S.carrier) (e : OpenPartialHomeomorph M3.carrier E3)
    (c : OpenPartialHomeomorph S.carrier E4) (x : E3) : E4 :=
  c (ι (e.symm x))

/-- Coordinate differential of the initial embedding. -/
def sliceDifferential (F : E3 → E4) (x : E3) : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of fun a i => partialDeriv (fun y => F y a) i x

/-- The embedding induces the prescribed metric and second fundamental form. The normal field
used for differentiation is constrained in a neighborhood, so its derivative represents the
second fundamental form of the embedding. -/
def InducesInitialData {M3 : SmoothManifold3} (d : VacuumInitialData M3)
    (S : SmoothLorentzianSpacetime) (τ : TimeOrientation S) (ι : M3.carrier → S.carrier) : Prop :=
  Topology.IsEmbedding ι ∧
  ContMDiff (modelWithCornersSelf ℝ E3) (modelWithCornersSelf ℝ E4) ⊤ ι ∧
  ∀ e ∈ smoothCharts E3 M3.carrier, ∀ c ∈ smoothCharts E4 S.carrier,
    ∀ p ∈ e.source, ι p ∈ c.source →
      let F := sliceCoords ι e c
      let x := e p
      let J := sliceDifferential F x
      let g := S.metric c (F x)
      (∀ i j : Fin 3,
        d.gbar e x i j = metricPair g (fun a => J a i) (fun a => J a j)) ∧
      ∃ (U : Set E3) (ν : E3 → E4),
        IsOpen U ∧ x ∈ U ∧ U ⊆ e.target ∩ (fun y => ι (e.symm y)) ⁻¹' c.source ∧
        ContDiffOn ℝ 1 ν U ∧
        (∀ y ∈ U, IsFutureUnitNormal (S.metric c (F y)) (τ.vec c (F y))
          (sliceDifferential F y) (ν y)) ∧
        ∀ i j : Fin 3,
          d.K e x i j = metricPair g
            (fun a => partialDeriv (fun y => ν y a) i x +
              ∑ b : Fin 4, ∑ l : Fin 4, christoffel (S.metric c) (F x) a b l * J b i * ν x l)
            (fun a => J a j)

/-- A globally hyperbolic vacuum development of initial data on M3. -/
structure GloballyHyperbolicVacuumDev {M3 : SmoothManifold3} (d : VacuumInitialData M3) where
  spacetime : SmoothLorentzianSpacetime
  vacuum : IsVacuum spacetime
  timeOrient : TimeOrientation spacetime
  embed : M3.carrier → spacetime.carrier
  induces : InducesInitialData d spacetime timeOrient embed
  cauchy : ∀ (I : Set ℝ) (γ : ℝ → spacetime.carrier),
    IsOpen I → IsFutureCurveOn spacetime timeOrient false I γ →
    IsPastInextendible spacetime I γ → IsFutureInextendible spacetime I γ →
    ∃! t : ℝ, t ∈ I ∧ γ t ∈ Set.range embed

/-- Every globally hyperbolic development embeds into the maximal one over the initial slice. -/
def IsMaximalGHD {M3 : SmoothManifold3} {d : VacuumInitialData M3}
    (D : GloballyHyperbolicVacuumDev d) : Prop :=
  ∀ D' : GloballyHyperbolicVacuumDev d,
    ∃ ψ : D'.spacetime.carrier → D.spacetime.carrier,
      IsIsometricEmbedding D'.spacetime D.spacetime D'.timeOrient D.timeOrient ψ ∧
      ∀ p : M3.carrier, ψ (D'.embed p) = D.embed p

/-- Causal or chronological future of a set, using directed causal or timelike segments. -/
def futureOf (S : SmoothLorentzianSpacetime) (τ : TimeOrientation S)
    (timelike : Bool) (B : Set S.carrier) : Set S.carrier :=
  {q | ∃ p ∈ B, (timelike = false ∧ p = q) ∨
    ∃ γ : ℝ → S.carrier,
      IsFutureCurveOn S τ timelike (Set.Icc 0 1) γ ∧ γ 0 = p ∧ γ 1 = q}

/-- A point is in the future domain of dependence when every past-inextendible causal curve
ending there meets the indicated part of the initial hypersurface. -/
def futureDependence (S : SmoothLorentzianSpacetime) (τ : TimeOrientation S)
    (B : Set S.carrier) : Set S.carrier :=
  {q | ∀ (I : Set ℝ) (γ : ℝ → S.carrier),
    IsGreatest I 0 → γ 0 = q → IsFutureCurveOn S τ false I γ →
    IsPastInextendible S I γ → ∃ t ∈ I, γ t ∈ B}

end

end CosmicCensorship


