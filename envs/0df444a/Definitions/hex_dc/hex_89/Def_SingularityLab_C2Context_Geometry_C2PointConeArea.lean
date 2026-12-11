-- Prove2me | Definitions.hex_dc.hex_89.Def_SingularityLab_C2Context_Geometry_C2PointConeArea
-- name    : SingularityLab_C2Context_Geometry_C2PointConeArea
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T02:24:12.2298+00:00
-- url     : https://prove2.me/theorems/dc899fc9-85e7-5878-8f31-f2f8b2371163
-- title:
--   Point-cone screen Gram area and log-area expansion
-- statement:
--   The actual angular fields of the point-cone geodesic family determine a screen Gram matrix using the spacetime metric. The source's Gram-determinant expression defines the corresponding area and its prescribed logarithmic-area expansion.
--
--   These quantities retain the displayed vertex, null initial data, frame and affine parameter. Their regularity and positivity hypotheses remain separate whenever an identity or focusing theorem uses them.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2PointConeArea.lean, retained declarations within lines 26–38. Publication snapshot 71bfd054da07a745863f0e1afdb08415dc7d9966; intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2PointConeArea.lean#L26-L38. The GitHub mirror push remains a separate publication operation. Exact definitions and the necessary proved construction helpers are supplied in this bundle. This is definition/statement context, not the full proof transfer of the mission goals.

import Mathlib
import Definitions.hex_e0.hex_4a.Def_SingularityLab_C2Context_Geometry_C2PointConeVariation



set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open ContinuousLinearMap Filter Topology Set MatrixODE
open scoped Matrix
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2
variable [T2Space X] [SecondCountableTopology X]
variable (S : LorentzSpacetimeC2 E X)

/-- Actual angular cross-sectional Gram matrix. -/
noncomputable def c2PointConeGram (p : X) (k l₀ : E) (f₀ : Fin 2 → E) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => S.gA (S.maxGeo p k 0) (S.c2PointConeAngularJ p k l₀ f₀ i)
    (S.c2PointConeAngularJ p k l₀ f₀ j) t

/-- ACTUAL area density from the angular Gram matrix, not abs(det A) by definition. -/
noncomputable def c2PointConeArea (p : X) (k l₀ : E) (f₀ : Fin 2 → E) (t : ℝ) : ℝ :=
  Real.sqrt (S.c2PointConeGram p k l₀ f₀ t).det

/-- Actual log-area derivative. Geometric at regular legal sections. -/
noncomputable def c2PointConeTheta (p : X) (k l₀ : E) (f₀ : Fin 2 → E) (t : ℝ) : ℝ :=
  deriv (fun s => Real.log (S.c2PointConeArea p k l₀ f₀ s)) t

end LorentzSpacetimeC2



namespace LorentzSpacetimeC2

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable {S : LorentzSpacetimeC2 E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E}














































end LorentzSpacetimeC2
end SingularityLab.Geometry


