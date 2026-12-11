-- Prove2me | Definitions.hex_cd.hex_3f.Def_SingularityLab_C2Context_Geometry_C2HPCurveEndpointDictionary
-- name    : SingularityLab_C2Context_Geometry_C2HPCurveEndpointDictionary
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T02:21:39.868314+00:00
-- url     : https://prove2.me/theorems/cd3fdb30-e75e-55b0-8145-0e786e20da4f
-- title:
--   Primary causal endpoints, horismos and future or past trapped sets
-- statement:
--   Causal and chronological endpoint relations are formed from the actual primary continuous-causal and smooth-timelike curve predicates. Their future and past horismos sets determine the corresponding trapped-set predicates.
--
--   Trapped sets retain nonemptiness, closedness, achronality and compactness of the appropriate horismos. Chronology and achronality use the same primary endpoint relations and the same spacetime orientation.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2HPCurveEndpointDictionary.lean, retained declarations within lines 58–88. Publication snapshot 71bfd054da07a745863f0e1afdb08415dc7d9966; verified original source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2HPCurveEndpointDictionary.lean#L58-L88. Exact definitions and the necessary proved construction helpers are supplied in this bundle. This is definition/statement context, not the full proof transfer of the mission goals.
--
--   Published software citation: He Wang, Singularity Theorems Formalization, version 0.1.0. GitHub v0.1.0: https://github.com/iphysresearch/singularity-theorems-formalization/tree/v0.1.0 . Versioned declaration source: https://github.com/iphysresearch/singularity-theorems-formalization/blob/v0.1.0/SingularityLab/Geometry/C2HPCurveEndpointDictionary.lean#L58-L88 . Zenodo DOI: https://doi.org/10.5281/zenodo.25089525 . ORCID: 0000-0002-1353-391X. License: Apache-2.0 for source code and documentation; CC BY 4.0 only for separately enumerated author-owned PDF appendices (none included in this software release).

import Mathlib
import Definitions.hex_4a.hex_fa.Def_SingularityLab_C2Context_Geometry_SG32Spec
import Definitions.hex_1d.hex_0a.Def_SingularityLab_C2Context_Geometry_C2HPCurveClassLocal
import Definitions.hex_0d.hex_18.Def_SingularityLab_C2Context_Geometry_C2Q3Spec



set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}





variable (S)

/-- Original smooth timelike endpoint chronology, with actual nonzero future
velocity INCLUDING both endpoints. No finite-PW conclusion appears here. -/
def C2HPChronEndpoint (x y : X) : Prop :=
  ∃ (σ : ℝ → X) (a b : ℝ), S.C2SmoothTLPiece σ a b ∧ σ a = x ∧ σ b = y

/-- PRIMARY HP continuous limiting causal curve endpoint relation. The actual
curve lives on a closed connected compact interval; a=b genuinely allows the
singleton reflexive case. No finite-PW endpoint assertion is a field. -/
def C2HPCausEndpoint (x y : X) : Prop :=
  ∃ (c : ℝ → X) (a b : ℝ), a ≤ b ∧ S.C2HPCausalCurveOn c (Icc a b) ∧
    c a = x ∧ c b = y

def C2HPIsChronological : Prop := ∀ x : X, ¬ S.C2HPChronEndpoint x x

def C2HPIsAchronal (Z : Set X) : Prop :=
  ∀ ⦃x⦄, x ∈ Z → ∀ ⦃y⦄, y ∈ Z → ¬ S.C2HPChronEndpoint x y




def C2HPEFut (Z : Set X) : Set X :=
  {y | (∃ x ∈ Z, S.C2HPCausEndpoint x y) ∧ ¬ ∃ x ∈ Z, S.C2HPChronEndpoint x y}

def C2HPEPast (Z : Set X) : Set X :=
  {x | (∃ y ∈ Z, S.C2HPCausEndpoint x y) ∧ ¬ ∃ y ∈ Z, S.C2HPChronEndpoint x y}

def C2HPIsFutureTrapped (Z : Set X) : Prop :=
  Z.Nonempty ∧ S.C2HPIsAchronal Z ∧ IsClosed Z ∧ IsCompact (S.C2HPEFut Z)

def C2HPIsPastTrapped (Z : Set X) : Prop :=
  Z.Nonempty ∧ S.C2HPIsAchronal Z ∧ IsClosed Z ∧ IsCompact (S.C2HPEPast Z)

variable {S}























end LorentzSpacetimeC2
end SingularityLab.Geometry


