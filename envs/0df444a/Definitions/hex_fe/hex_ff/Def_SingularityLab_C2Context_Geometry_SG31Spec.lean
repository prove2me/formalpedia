-- Prove2me | Definitions.hex_fe.hex_ff.Def_SingularityLab_C2Context_Geometry_SG31Spec
-- name    : SingularityLab_C2Context_Geometry_SG31Spec
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T02:16:17.333046+00:00
-- url     : https://prove2.me/theorems/feff5304-0936-5520-bdbf-0693800f235b
-- title:
--   Actual C² tidal genericity and Jacobi reconvergence predicates
-- statement:
--   The retained tidal-form and curvature-polynomial definitions are evaluated from the actual C² metric and tangent vector. Their nonvanishing gives the source's pointwise genericity condition.
--
--   The retained reconvergence predicate records its specified Jacobi/expansion data along the same actual geodesic and domain. It is a defined input condition, distinct from proving that a geometric cone satisfies it.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/SG31Spec.lean, retained declarations within lines 78–116. Publication snapshot 71bfd054da07a745863f0e1afdb08415dc7d9966; intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/SG31Spec.lean#L78-L116. The GitHub mirror push remains a separate publication operation. Exact definitions and the necessary proved construction helpers are supplied in this bundle. This is definition/statement context, not the full proof transfer of the mission goals.

import Mathlib
import Definitions.hex_b3.hex_bd.Def_SingularityLab_C2Context_Geometry_C2HalfDefs
import Definitions.hex_53.hex_2d.Def_SingularityLab_C2Context_Geometry_C2TwoChartDefs
import Definitions.hex_83.hex_86.Def_SingularityLab_C2Context_Geometry_C2CausalDefs
import Definitions.hex_8f.hex_49.Def_SingularityLab_C2Context_Geometry_C2ConjDefs




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG31Spec

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral MatrixODE Matrix


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]



/-- (Construction) tidal form of an actual `C²` chart metric: `ρ_T(a,b) = g(R(a,T)T, b)`. -/
noncomputable def tidalFormC2 (M : LorentzMetricC2 E) (x T a b : E) : ℝ :=
  M.g x (M.riem x a T T) b

/-- (Construction) the HP genericity tensor (times 4) of the actual `C²` curvature,
`t(a)ρ(b,c)t(d) − t(b)ρ(a,c)t(d) − t(a)ρ(b,d)t(c) + t(b)ρ(a,d)t(c)` with `t = g(T,·)`. -/
noncomputable def genTensorC2 (M : LorentzMetricC2 E) (x T a b c d : E) : ℝ :=
  M.g x T a * tidalFormC2 M x T b c * M.g x T d - M.g x T b * tidalFormC2 M x T a c * M.g x T d -
    M.g x T a * tidalFormC2 M x T b d * M.g x T c + M.g x T b * tidalFormC2 M x T a d * M.g x T c

/-- **Generic vector** of an actual `C²` chart metric (HP 1970 (3.10)). -/
def IsGenericVecC2 (M : LorentzMetricC2 E) (x T : E) : Prop :=
  ∃ a b c d : E, genTensorC2 M x T a b c d ≠ 0

/-- **Genericity at `x` in the direction `v`** (preferred chart). -/
def IsGenericAtC2 (S : LorentzSpacetimeC2 E X) (x : X) (v : E) : Prop :=
  IsGenericVecC2 (S.met x) (chartAt E x x) v





/-- (Construction) **actual reconverging data at `t₁`** along `G` from `G 0`. -/
def C2ReconvergingAt (S : LorentzSpacetimeC2 E X) (d : ℕ) (G : ℝ → X) (D : Set ℝ)
    (t₁ θ₁ : ℝ) : Prop :=
  ∃ (l : ℝ → E) (f J : Fin d → ℝ → E), S.IsNullFrameAlong G l f D ∧
    (∀ j, S.IsJacobiAlong G (J j) D) ∧ (∀ j, J j 0 = 0) ∧ (∀ j, S.covDA G (J j) 0 = f j 0) ∧
    t₁ ∈ D ∧ 0 < t₁ ∧ (S.jacobiMatA G f J t₁).det ≠ 0 ∧
    theta (S.jacobiMatA G f J t₁) (S.jacobiMatA' G f J t₁) = θ₁ ∧ θ₁ < 0





























end SG31Spec

end SingularityLab.Geometry


