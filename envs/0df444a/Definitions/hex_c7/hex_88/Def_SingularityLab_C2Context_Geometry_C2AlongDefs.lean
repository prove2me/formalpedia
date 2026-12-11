-- Prove2me | Definitions.hex_c7.hex_88.Def_SingularityLab_C2Context_Geometry_C2AlongDefs
-- name    : SingularityLab_C2Context_Geometry_C2AlongDefs
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T02:10:08.399023+00:00
-- url     : https://prove2.me/theorems/c7886442-4054-5065-a09b-4f2791179bf2
-- title:
--   Covariant derivatives, parallel fields and Jacobi fields along C² geodesics
-- statement:
--   Vector fields along an actual spacetime curve are differentiated using its actual coordinate connection. The retained definitions specify covariant first and second derivatives, parallelism, the Jacobi equation and legal parallel null-frame data along the same parameter domain.
--
--   The associated Jacobi matrix readings and their derivative readings are evaluated in those actual frames and that same spacetime metric.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2AlongDefs.lean, retained declarations within lines 50–120. Publication snapshot 71bfd054da07a745863f0e1afdb08415dc7d9966; intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2AlongDefs.lean#L50-L120. The GitHub mirror push remains a separate publication operation. Exact definitions and the necessary proved construction helpers are supplied in this bundle. This is definition/statement context, not the full proof transfer of the mission goals.

import Mathlib
import Definitions.hex_45.hex_53.Def_SingularityLab_C2Context_Geometry_C2SpacetimeDefs




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E)



end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]

/-- Metric-independent regularity of a field along `γ` at `t`: its representative in the fixed
chart `chartAt E (γ t)` is differentiable at `t`. -/
def AlongDiffAt (γ : ℝ → X) (V : ℝ → E) (t : ℝ) : Prop :=
  DifferentiableAt ℝ (rep (chartAt E (γ t)) γ V) t

namespace LorentzSpacetimeC2

variable [T2Space X] [SecondCountableTopology X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable (S : LorentzSpacetimeC2 E X)

/-- **Covariant derivative along `γ`** (base-point chart frozen): with `c = chartAt E (γ t)`,
`D_tV(t) = (rep c γ V)'(t) + Γ_c(c(γ t))((c∘γ)'(t), V t)`. -/
noncomputable def covDA (γ : ℝ → X) (V : ℝ → E) (t : ℝ) : E :=
  (S.met (γ t)).covD (fun s => chartAt E (γ t) (γ s)) (rep (chartAt E (γ t)) γ V) t

/-- Curvature along `γ`: `R(U,V)W` at `γ t` (preferred chart). -/
noncomputable def riemA (γ : ℝ → X) (U V W : ℝ → E) (t : ℝ) : E :=
  (S.met (γ t)).riem (chartAt E (γ t) (γ t)) (U t) (V t) (W t)



/-- Twice covariantly differentiable along `γ` at `t` (fixed-chart regularity only). -/
def CovDiff2At (γ : ℝ → X) (V : ℝ → E) (t : ℝ) : Prop :=
  AlongDiffAt γ V t ∧ AlongDiffAt γ (S.covDA γ V) t

/-- `V` is parallel along `γ` at `t`: fixed-chart differentiable and `D_tV = 0`. -/
def ParallelAt (γ : ℝ → X) (V : ℝ → E) (t : ℝ) : Prop :=
  AlongDiffAt γ V t ∧ S.covDA γ V t = 0

/-- `V` is parallel along `γ` on `I`. -/
def IsParallelAlong (γ : ℝ → X) (V : ℝ → E) (I : Set ℝ) : Prop := ∀ t ∈ I, S.ParallelAt γ V t

/-- `J` satisfies the Jacobi equation `D_t²J + R(J,γ')γ' = 0` at `t`. -/
def JacobiAt (γ : ℝ → X) (J : ℝ → E) (t : ℝ) : Prop :=
  S.CovDiff2At γ J t ∧ S.covDA γ (S.covDA γ J) t + S.riemA γ J (vel γ) (vel γ) t = 0

/-- `J` is a Jacobi field along `γ` on `I`. -/
def IsJacobiAlong (γ : ℝ → X) (J : ℝ → E) (I : Set ℝ) : Prop := ∀ t ∈ I, S.JacobiAt γ J t

variable {d : ℕ}



/-- **Null parallel frame** `(k = γ', l, e)` along a space-time geodesic (screen `e`). -/
structure IsNullFrameAlong (γ : ℝ → X) (l : ℝ → E) (e : Fin d → ℝ → E) (I : Set ℝ) : Prop where
  geod : S.IsSpacetimeGeodesic γ I
  parallel_l : S.IsParallelAlong γ l I
  parallel : ∀ i, S.IsParallelAlong γ (e i) I
  null : ∀ t ∈ I, S.gA γ (vel γ) (vel γ) t = 0
  null_l : ∀ t ∈ I, S.gA γ l l t = 0
  cross : ∀ t ∈ I, S.gA γ (vel γ) l t = -1
  perp_k : ∀ t ∈ I, ∀ i, S.gA γ (vel γ) (e i) t = 0
  perp_l : ∀ t ∈ I, ∀ i, S.gA γ l (e i) t = 0
  orthonormal : ∀ t ∈ I, ∀ i j, S.gA γ (e i) (e j) t = if i = j then 1 else 0

/-- `A_ij = g(e_i, J_j)` along `γ`. -/
noncomputable def jacobiMatA (γ : ℝ → X) (e J : Fin d → ℝ → E) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ := fun i j => S.gA γ (e i) (J j) t

/-- `P_ij = g(e_i, D_tJ_j)` along `γ`. -/
noncomputable def jacobiMatA' (γ : ℝ → X) (e J : Fin d → ℝ → E) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ := fun i j => S.gA γ (e i) (S.covDA γ (J j)) t



end LorentzSpacetimeC2

end SingularityLab.Geometry


