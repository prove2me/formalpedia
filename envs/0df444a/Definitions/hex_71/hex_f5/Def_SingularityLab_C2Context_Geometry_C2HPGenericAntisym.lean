-- Prove2me | Definitions.hex_71.hex_f5.Def_SingularityLab_C2Context_Geometry_C2HPGenericAntisym
-- name    : SingularityLab_C2Context_Geometry_C2HPGenericAntisym
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T02:22:08.516434+00:00
-- url     : https://prove2.me/theorems/71f5a069-6460-584a-890d-473cb53e47e3
-- title:
--   The actual double-antisymmetrized HP causal genericity tensor
-- statement:
--   The genericity tensor is formed from the actual metric and lowered curvature by independent half-weight antisymmetrizations in its first and last index pairs. Their combination has the normalized factor $1/4$.
--
--   The pointwise nonvanishing predicate and its all-maximal-causal-geodesic version use that actual tensor, with the generic point required to belong to the displayed geodesic's own parameter domain.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2HPGenericAntisym.lean, retained declarations within lines 28–132. Publication snapshot 71bfd054da07a745863f0e1afdb08415dc7d9966; verified original source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2HPGenericAntisym.lean#L28-L132. Exact definitions and the necessary proved construction helpers are supplied in this bundle. This is definition/statement context, not the full proof transfer of the mission goals.
--
--   Published software citation: He Wang, Singularity Theorems Formalization, version 0.1.0. GitHub v0.1.0: https://github.com/iphysresearch/singularity-theorems-formalization/tree/v0.1.0 . Versioned declaration source: https://github.com/iphysresearch/singularity-theorems-formalization/blob/v0.1.0/SingularityLab/Geometry/C2HPGenericAntisym.lean#L28-L132 . Zenodo DOI: https://doi.org/10.5281/zenodo.25089525 . ORCID: 0000-0002-1353-391X. License: Apache-2.0 for source code and documentation; CC BY 4.0 only for separately enumerated author-owned PDF appendices (none included in this software release).

import Mathlib
import Definitions.hex_3a.hex_fc.Def_SingularityLab_C2Context_Geometry_C2HPConvention




set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set SG31Spec

namespace HPConvention

variable {A : Type*}

/-- Independent half-weight antisymmetrization in the first and last pairs.
The operation is metric-independent and is defined on an arbitrary raw F. -/
noncomputable def doubleAntisym (F : A → A → A → A → ℝ) (a b e f : A) : ℝ :=
  (F a b e f - F b a e f - F a b f e + F b a f e) / 4



end HPConvention

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E) {x : E}

/-- Actual unantisymmetrized product k_a R_bcde k_f k^c k^d.
The free slots are a,b,e,f.  Both contracted slots are the same actual T. -/
noncomputable def hpGenericRaw (x T a b e f : E) : ℝ :=
  M.hpG x T a * M.hpLoweredRiem x b T T e * M.hpG x T f

/-- The actual normalized tensor in HP 1970 (3.10), obtained by applying the
independent generic double-antisymmetrization operation to the raw product. -/
noncomputable def hpGenericAntisym (x T a b e f : E) : ℝ :=
  HPConvention.doubleAntisym (M.hpGenericRaw x T) a b e f











/-- There is a real evaluation of the original normalized tensor which is nonzero. -/
def HPIsGenericVecAntisym (x T : E) : Prop :=
  ∃ a b e f : E, M.hpGenericAntisym x T a b e f ≠ 0





end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

/-- Actual preferred-chart reading of the raw, normalized HP tensor. -/
def C2HPIsGenericAtAntisym (p : X) (v : E) : Prop :=
  (S.met p).HPIsGenericVecAntisym (chartAt E p p) v



/-- Original maximal causal geodesic quantifiers applied to the actual
normalized HP tensor: every actual maximal G/D has a legal generic point.
This is not a selected line, a complete-test family, or a Ricci positivity field. -/
def C2HPCausalGenericAntisym : Prop :=
  ∀ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D →
    (∀ t ∈ D, S.C2ConeAt (G t) (vel (E := E) G t)) →
    ∃ t ∈ D, S.C2HPIsGenericAtAntisym (G t) (vel G t)



end LorentzSpacetimeC2
end SingularityLab.Geometry


