-- Prove2me | Definitions.hex_7c.hex_3c.Def_SingularityLab_C2Context_Geometry_C2HP1970Statement
-- name    : SingularityLab_C2Context_Geometry_C2HP1970Statement
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T02:24:43.49763+00:00
-- url     : https://prove2.me/theorems/7c3c2214-208a-5a62-a1f1-a33af4c275b6
-- title:
--   Same-carrier embedded HP initial data and exact target propositions
-- statement:
--   An embedded carrier chart is an actual local topological embedding from an open parameter domain, with image equal to the displayed carrier intersected with an open ambient chart region. The retained future-trapped-surface and compact-spacelike-hypersurface types keep one nonempty compact closed carrier and require their actual local geometric data on that same carrier.
--
--   The past-cone Jacobi predicate tests every prescribed future null initial vector and uses its negative for the actual past generator. The retained initial disjunction and causal-core/Ricci target propositions state the exact hypotheses and the finite unattained upper-or-lower affine-endpoint conclusion; they do not store a global contradiction as a field.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2HP1970Statement.lean, retained declarations within lines 25–94. Publication snapshot 71bfd054da07a745863f0e1afdb08415dc7d9966; verified original source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2HP1970Statement.lean#L25-L94. Exact definitions and the necessary proved construction helpers are supplied in this bundle. This is definition/statement context, not the full proof transfer of the mission goals.
--
--   Published software citation: He Wang, Singularity Theorems Formalization, version 0.1.0. GitHub v0.1.0: https://github.com/iphysresearch/singularity-theorems-formalization/tree/v0.1.0 . Versioned declaration source: https://github.com/iphysresearch/singularity-theorems-formalization/blob/v0.1.0/SingularityLab/Geometry/C2HP1970Statement.lean#L25-L94 . Zenodo DOI: https://doi.org/10.5281/zenodo.25089525 . ORCID: 0000-0002-1353-391X. License: Apache-2.0 for source code and documentation; CC BY 4.0 only for separately enumerated author-owned PDF appendices (none included in this software release).

import Mathlib
import Definitions.hex_d0.hex_21.Def_SingularityLab_C2Context_Geometry_C2HPComplete
import Definitions.hex_55.hex_8f.Def_SingularityLab_C2Context_Geometry_C2OrientedTrappedFocal




set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- An actual local topological parameterization of exactly the given embedded carrier.
The open parameter domain imposes no boundary; differentiability and the metric are supplied
separately by the surface/hypersurface predicates. -/
structure C2EmbeddedCarrierChart {d : ℕ} (Z : Set X)
    (σ : (Fin d → ℝ) → X) (u₀ : Fin d → ℝ) where
  parameterDomain : Set (Fin d → ℝ)
  parameterOpen : IsOpen parameterDomain
  base_mem : u₀ ∈ parameterDomain
  ambientDomain : Set X
  ambientOpen : IsOpen ambientDomain
  point_mem : σ u₀ ∈ ambientDomain
  embedding : IsEmbedding (fun u : parameterDomain => σ u)
  image_eq : σ '' parameterDomain = Z ∩ ambientDomain

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

/-- One compact embedded surface with two different future null normal rays and negative
expansions in every selected local chart.  All charts parameterize the displayed carrier. -/
structure C2EmbeddedFutureTrappedSurface where
  carrier : Set X
  nonempty : carrier.Nonempty
  compact : IsCompact carrier
  closed : IsClosed carrier
  local_trapped : ∀ x ∈ carrier, ∃ P : C2SelectedFutureTrappedPoint S,
    P.σ P.u₀ = x ∧ Nonempty (C2EmbeddedCarrierChart carrier P.σ P.u₀)

/-- One compact embedded spacelike hypersurface, with local charts on this very carrier.
No achronality is added here: the HP hypersurface branch also needs its covering-space argument.
-/
structure C2EmbeddedCompactSpacelikeHypersurface where
  carrier : Set X
  nonempty : carrier.Nonempty
  compact : IsCompact carrier
  closed : IsClosed carrier
  local_spacelike : ∀ x ∈ carrier, ∃ (σ : (Fin 3 → ℝ) → X) (u₀ : Fin 3 → ℝ),
    σ u₀ = x ∧ S.C2SpacelikeHypersurfaceAt σ u₀ ∧
      Nonempty (C2EmbeddedCarrierChart carrier σ u₀)

/-- All past null generators through the same vertex reconverge.  Every nonzero future null
initial vector is tested; negating it gives the past generator with increasing affine parameter.
This is a Jacobi-expansion formulation; equivalence to the original geometric wording is open.
-/
def C2PastConeReconvergence (p : X) : Prop :=
  ∀ v : E, S.C2ConeAt p v → (S.met p).g (chartAt E p p) v v = 0 →
    ∃ t₁ θ₁ : ℝ, SG31Spec.C2ReconvergingAt S 2
      (S.maxGeo p (-v) 0) (S.maxDom p (-v) 0) t₁ θ₁

/-- The three geometrically typed HP 1970 initial alternatives; no trapped-set or global
contradiction conclusion is stored as a field. -/
def C2HP1970Initial : Prop :=
  Nonempty (C2EmbeddedFutureTrappedSurface S) ∨
    (∃ p : X, S.C2PastConeReconvergence p) ∨
    Nonempty (C2EmbeddedCompactSpacelikeHypersurface S)

/-- OPEN target: HP 1970 p.538, equations (3.1)--(3.3).  This proposition is not a theorem. -/
def C2HP1970CausalCoreStatement : Prop :=
  ConnectedSpace X → Module.finrank ℝ E = 4 →
    S.C2IsChronological → S.C2AllCausalGeodesicsConjugate →
      ((∃ Z : Set X, S.C2IsFutureTrapped Z) ∨ (∃ Z : Set X, S.C2IsPastTrapped Z)) → False

/-- OPEN target: geometric Ricci version of HP 1970 p.544, with a finite actual maximal affine
endpoint.  No global hyperbolicity, noncompact Cauchy surface, or unproved core is a premise. -/
def C2HP1970RicciStatement : Prop :=
  ConnectedSpace X → Module.finrank ℝ E = 4 →
    S.C2IsChronological → S.C2RicciConvergence → S.C2CausalGeneric → S.C2HP1970Initial →
      ∃ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D ∧
        (∀ t ∈ D, S.C2ConeAt (G t) (vel (E := E) G t)) ∧ ∃ T : ℝ,
          (IsLUB D T ∧ ∀ t ∈ D, t < T) ∨ (IsGLB D T ∧ ∀ t ∈ D, T < t)





end LorentzSpacetimeC2
end SingularityLab.Geometry


