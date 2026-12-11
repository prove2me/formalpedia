-- Prove2me | Definitions.hex_e0.hex_4a.Def_SingularityLab_C2Context_Geometry_C2PointConeVariation
-- name    : SingularityLab_C2Context_Geometry_C2PointConeVariation
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T02:20:58.595614+00:00
-- url     : https://prove2.me/theorems/e04a7687-6792-5f06-b520-ed71bd47027b
-- title:
--   Actual null point-cone frames and angular geodesic families
-- statement:
--   A legal point-cone frame records the actual null initial vectors and orthonormal screen vectors at the cone vertex. Angular perturbations of the initial direction determine actual maximal geodesic family members through that same vertex.
--
--   The angular Jacobi-field reading is the prescribed derivative of that actual family. These are constructions from the same spacetime's maximal initial-value geodesics, not independently supplied variation fields.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2PointConeVariation.lean, retained declarations within lines 21–127. Publication snapshot 71bfd054da07a745863f0e1afdb08415dc7d9966; intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2PointConeVariation.lean#L21-L127. The GitHub mirror push remains a separate publication operation. Exact definitions and the necessary proved construction helpers are supplied in this bundle. This is definition/statement context, not the full proof transfer of the mission goals.

import Mathlib
import Definitions.hex_00.hex_f2.Def_SingularityLab_C2Context_Geometry_C2HPDefs




set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The explicit quadratic angular parametrization in a null frame. -/
noncomputable def c2PointConeDirection (k l : E) (f : Fin 2 → E) (w : Fin 2 → ℝ) : E :=
  k + ∑ j, w j • f j + ((∑ j, w j ^ 2) / 2) • l









variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable (S : LorentzSpacetimeC2 E X)

/-- Purely algebraic actual initial null frame, not a Jacobi/focusing field. -/
structure C2PointConeFrame (p : X) (k l : E) (f : Fin 2 → E) : Prop where
  null_k : (S.met p).g (chartAt E p p) k k = 0
  null_l : (S.met p).g (chartAt E p p) l l = 0
  cross : (S.met p).g (chartAt E p p) k l = -1
  perp_k : ∀ j, (S.met p).g (chartAt E p p) k (f j) = 0
  perp_l : ∀ j, (S.met p).g (chartAt E p p) l (f j) = 0
  orthonormal : ∀ i j, (S.met p).g (chartAt E p p) (f i) (f j) = if i = j then 1 else 0

variable {S}







variable (S)

/-- EXPLICIT actual initial-value family; famC is the already-constructed
actual maxGeo, not a supplied ODE/geodesic family. -/
noncomputable def c2PointConeFamily (p : X) (k l : E) (f : Fin 2 → E)
    (w : Fin 2 → ℝ) : ℝ → X :=
  S.famC (chartAt E p) 0 (chartAt E p p, c2PointConeDirection k l f w)

/-- Its actual angular derivative, not an arbitrarily chosen Jacobi field. -/
noncomputable def c2PointConeAngularJ (p : X) (k l : E) (f : Fin 2 → E)
    (j : Fin 2) : ℝ → E :=
  varField (fun s : ℝ => S.c2PointConeFamily p k l f (Pi.single j s))

variable {S}











end LorentzSpacetimeC2
end SingularityLab.Geometry


