-- Prove2me | Definitions.hex_87.hex_68.Def_CosmicCensorship_NullInfinity
-- name    : CosmicCensorship_NullInfinity
-- status  : Definition
-- author  : @LG
-- created : 2026-12-14T17:21:00.487387+00:00
-- url     : https://prove2.me/theorems/8768a368-541a-578c-aace-47e09f835069
-- title:
--   Weak cosmic censorship: null infinity completeness (verbatim)
-- statement:
--   Transplanted verbatim from the source: InitialDomain (relatively compact smooth domain), future/outgoing/incoming null boundaries, null rays and generators (IsNullRayOn, HasInitialNullVelocity, IsNullGenerator, IsGeneratedBoundary), and HasCompleteFutureNullInfinity (Christodoulou's intrinsic completeness criterion: incoming generators of larger domains meet the fixed outgoing boundary with arbitrarily large remaining affine length). IsGeneratedBoundary rules out vacuous universal length conditions.
-- source:
--   https://github.com/lefttosolve2/open-math-agents/blob/main/statements/wpc-weak-cosmic-censorship.lean

import Mathlib
import Definitions.hex_2b.hex_68.Def_CosmicCensorship_Core

namespace CosmicCensorship

open scoped Matrix BigOperators

noncomputable section

/-- A relatively compact smooth initial domain, given by a defining function that is negative
inside the domain. Its differential is nonzero on the boundary. -/
structure InitialDomain (M3 : SmoothManifold3) where
  region : Set M3.carrier
  definingFunction : M3.carrier → ℝ
  connected : IsConnected region
  compactClosure : IsCompact (closure region)
  smooth : ContMDiff (modelWithCornersSelf ℝ E3) (modelWithCornersSelf ℝ ℝ) ⊤ definingFunction
  region_eq : region = {p | definingFunction p < 0}
  boundary_eq : frontier region = {p | definingFunction p = 0}
  boundary_nonempty : (frontier region).Nonempty
  regular : ∀ p ∈ frontier region, ∀ e ∈ smoothCharts E3 M3.carrier, p ∈ e.source →
    ∃ i : Fin 3, partialDeriv (fun x => definingFunction (e.symm x)) i (e p) ≠ 0

/-- The part of a spacetime boundary to the future of the initial slice, including its
initial cross-section. -/
def futureBoundary {M3 : SmoothManifold3} {d : VacuumInitialData M3}
    (D : GloballyHyperbolicVacuumDev d) (B : InitialDomain M3)
    (U : Set D.spacetime.carrier) : Set D.spacetime.carrier :=
  (frontier U ∩ futureOf D.spacetime D.timeOrient true (Set.range D.embed)) ∪
    D.embed '' frontier B.region

/-- The outgoing null boundary of the causal future of B. -/
def outgoingBoundary {M3 : SmoothManifold3} {d : VacuumInitialData M3}
    (D : GloballyHyperbolicVacuumDev d) (B : InitialDomain M3) : Set D.spacetime.carrier :=
  futureBoundary D B (futureOf D.spacetime D.timeOrient false (D.embed '' B.region))

/-- The incoming null boundary of the future domain of dependence of B. -/
def incomingBoundary {M3 : SmoothManifold3} {d : VacuumInitialData M3}
    (D : GloballyHyperbolicVacuumDev d) (B : InitialDomain M3) : Set D.spacetime.carrier :=
  futureBoundary D B (futureDependence D.spacetime D.timeOrient (D.embed '' B.region))

/-- A future-directed affine null geodesic on an interval in a specified boundary.
The Christoffel term is included in the coordinate acceleration equation. -/
def IsNullRayOn (S : SmoothLorentzianSpacetime) (τ : TimeOrientation S)
    (H : Set S.carrier) (I : Set ℝ) (γ : ℝ → S.carrier) : Prop :=
  0 ∈ I ∧ I ⊆ Set.Ici 0 ∧ Set.OrdConnected I ∧ (∃ t ∈ I, 0 < t) ∧
  Set.MapsTo γ I H ∧ ContinuousOn γ I ∧
  ∀ t ∈ I, ∀ e ∈ smoothCharts E4 S.carrier, γ t ∈ e.source →
    let c := fun u => e (γ u)
    let v := deriv c t
    let g := S.metric e (c t)
    ContDiffAt ℝ 2 c t ∧ metricPair g v v = 0 ∧
    metricPair g v (τ.vec e (c t)) < 0 ∧
    ∀ k : Fin 4,
      deriv (deriv c) t k +
        (∑ i : Fin 4, ∑ j : Fin 4, christoffel (S.metric e) (c t) k i j * v i * v j) = 0

/-- A boundary ray has the normalized initial spatial normal velocity. In spacetime coordinates
this is T + dι(N) on the outgoing boundary and T − dι(N) on the incoming boundary. -/
def HasInitialNullVelocity {M3 : SmoothManifold3} {d : VacuumInitialData M3}
    (D : GloballyHyperbolicVacuumDev d) (B : InitialDomain M3)
    (outgoing : Bool) (p : M3.carrier) (γ : ℝ → D.spacetime.carrier) : Prop :=
  γ 0 = D.embed p ∧
  ∀ e ∈ smoothCharts E3 M3.carrier, ∀ c ∈ smoothCharts E4 D.spacetime.carrier,
    p ∈ e.source → D.embed p ∈ c.source →
      let x := e p
      let y := c (D.embed p)
      let J := sliceDifferential (sliceCoords D.embed e c) x
      ∃ (T : E4) (N : E3) (k : ℝ),
        IsFutureUnitNormal (D.spacetime.metric c y) (D.timeOrient.vec c y) J T ∧
        0 < k ∧ metricPair (d.gbar e x) N N = 1 ∧
        (∀ i : Fin 3, metricPair (d.gbar e x) N (Pi.single i 1) =
          k * partialDeriv (fun u => B.definingFunction (e.symm u)) i x) ∧
        deriv (fun t => c (γ t)) 0 = if outgoing then T + J *ᵥ N else T - J *ᵥ N

/-- A maximal affine ray starting on the initial boundary. Extensions must stay in the same
null boundary. A geodesic that leaves the boundary is not extended past that exit. -/
def IsNullGenerator {M3 : SmoothManifold3} {d : VacuumInitialData M3}
    (D : GloballyHyperbolicVacuumDev d) (B : InitialDomain M3) (outgoing : Bool)
    (H : Set D.spacetime.carrier) (p : M3.carrier)
    (I : Set ℝ) (γ : ℝ → D.spacetime.carrier) : Prop :=
  p ∈ frontier B.region ∧ HasInitialNullVelocity D B outgoing p γ ∧
  IsNullRayOn D.spacetime D.timeOrient H I γ ∧
  ¬ ∃ (J : Set ℝ) (η : ℝ → D.spacetime.carrier),
    I ⊂ J ∧ Set.EqOn η γ I ∧ HasInitialNullVelocity D B outgoing p η ∧
      IsNullRayOn D.spacetime D.timeOrient H J η

/-- The family of generators exists over the whole initial boundary and covers the null
boundary. These conditions also rule out vacuous universal length conditions. -/
def IsGeneratedBoundary {M3 : SmoothManifold3} {d : VacuumInitialData M3}
    (D : GloballyHyperbolicVacuumDev d) (B : InitialDomain M3) (outgoing : Bool)
    (H : Set D.spacetime.carrier) : Prop :=
  (∀ p ∈ frontier B.region, ∃ I γ, IsNullGenerator D B outgoing H p I γ) ∧
  (∀ q ∈ H, ∃ p I γ, IsNullGenerator D B outgoing H p I γ ∧ q ∈ γ '' I)

/-- Christodoulou's intrinsic completeness criterion. For every affine-length bound A,
all incoming generators of a single larger initial domain must meet the fixed outgoing
boundary and have at least A units of affine parameter remaining on the incoming boundary. -/
def HasCompleteFutureNullInfinity {M3 : SmoothManifold3} {d : VacuumInitialData M3}
    (D : GloballyHyperbolicVacuumDev d) : Prop :=
  ∃ B₀ : InitialDomain M3,
    let C₀ := outgoingBoundary D B₀
    IsGeneratedBoundary D B₀ true C₀ ∧
    (∀ p I γ, IsNullGenerator D B₀ true C₀ p I γ → ¬ BddAbove I) ∧
    ∀ A : ℝ, 0 < A →
      ∃ B : InitialDomain M3, closure B₀.region ⊆ B.region ∧
        let C := incomingBoundary D B
        IsGeneratedBoundary D B false C ∧
        ∀ p I γ, IsNullGenerator D B false C p I γ →
          ∃ t ∈ I, γ t ∈ C₀ ∧ t + A ∈ I

end

end CosmicCensorship


