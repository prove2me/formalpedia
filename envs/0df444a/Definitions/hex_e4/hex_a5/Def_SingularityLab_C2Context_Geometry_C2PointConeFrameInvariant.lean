-- Prove2me | Definitions.hex_e4.hex_a5.Def_SingularityLab_C2Context_Geometry_C2PointConeFrameInvariant
-- name    : SingularityLab_C2Context_Geometry_C2PointConeFrameInvariant
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T02:27:41.15159+00:00
-- url     : https://prove2.me/theorems/e4a58284-118e-5cfa-9eb3-19c491480cd2
-- title:
--   All-direction and all-frame past-cone area reconvergence
-- statement:
--   At the same cone vertex, every relevant nonzero future causal null vector is tested, and the actual past generator uses the negative of that vector. The retained predicate requires the prescribed actual area-reconvergence condition for every legal physical frame for that past initial direction.
--
--   The universal frame and direction quantifiers are part of the input condition; a selected ray or preferred frame does not suffice.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2PointConeFrameInvariant.lean, retained declarations within lines 126–131. Publication snapshot 71bfd054da07a745863f0e1afdb08415dc7d9966; verified original source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2PointConeFrameInvariant.lean#L126-L131. Exact definitions and the necessary proved construction helpers are supplied in this bundle. This is definition/statement context, not the full proof transfer of the mission goals.
--
--   Published software citation: He Wang, Singularity Theorems Formalization, version 0.1.0. GitHub v0.1.0: https://github.com/iphysresearch/singularity-theorems-formalization/tree/v0.1.0 . Versioned declaration source: https://github.com/iphysresearch/singularity-theorems-formalization/blob/v0.1.0/SingularityLab/Geometry/C2PointConeFrameInvariant.lean#L126-L131 . Zenodo DOI: https://doi.org/10.5281/zenodo.25089525 . ORCID: 0000-0002-1353-391X. License: Apache-2.0 for source code and documentation; CC BY 4.0 only for separately enumerated author-owned PDF appendices (none included in this software release).

import Mathlib
import Definitions.hex_e3.hex_e4.Def_SingularityLab_C2Context_Geometry_C2HPGlobalBridge
import Definitions.hex_78.hex_65.Def_SingularityLab_C2Context_Geometry_C2PointConeTrigger
import Definitions.hex_c5.hex_1e.Def_SingularityLab_C2Context_Geometry_C2NormalDirectionCompactCover



set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open ContinuousLinearMap Filter Topology Set MatrixODE
open scoped Matrix
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable [Fact (Module.finrank ℝ E = 4)]
variable {S : LorentzSpacetimeC2 E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E}













variable (S)

/-- ALL original directions and ALL legal initial frames, followed on the same
actual past generators with initial -v. -/
def C2PastConeAreaReconvergenceAllFrames (p : X) : Prop :=
  ∀ v : E, S.C2ConeAt p v → (S.met p).g (chartAt E p p) v v = 0 →
    ∀ (l : E) (f : Fin 2 → E), S.C2PointConeFrame p (-v) l f →
      S.C2PointConeAreaReconvergingWith p (-v) l f

variable {S}





end LorentzSpacetimeC2
end SingularityLab.Geometry


