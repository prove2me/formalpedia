-- Prove2me | Definitions.hex_3a.hex_fc.Def_SingularityLab_C2Context_Geometry_C2HPConvention
-- name    : SingularityLab_C2Context_Geometry_C2HPConvention
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T02:19:33.842149+00:00
-- url     : https://prove2.me/theorems/3afc3bdc-d9a7-5b20-8bb3-7e40722760cd
-- title:
--   Hawking–Penrose metric and curvature convention definitions
-- statement:
--   For the same actual C² metric, the Hawking–Penrose metric convention uses $g_{\mathrm{HP}}=-g$. The corresponding Riemann operator, lowered curvature and Ricci contraction are defined from the source's actual differential expressions.
--
--   The included curvature identity records the precise sign conversion needed by the retained formulas. This convention layer fixes the tensors used by the unit-timelike Ricci and genericity predicates.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2HPConvention.lean, retained declarations within lines 41–224. Publication snapshot 71bfd054da07a745863f0e1afdb08415dc7d9966; intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2HPConvention.lean#L41-L224. The GitHub mirror push remains a separate publication operation. Exact definitions and the necessary proved construction helpers are supplied in this bundle. This is definition/statement context, not the full proof transfer of the mission goals.

import Mathlib
import Definitions.hex_00.hex_f2.Def_SingularityLab_C2Context_Geometry_C2HPDefs




set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set SG31Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E) {x : E}



noncomputable def hpG (x : E) : E →L[ℝ] E →L[ℝ] ℝ := -M.g x



























/-- Raw vector coefficient of the actual coordinate covector commutator.
The lower arguments are in HP's printed order c,a,b. -/
noncomputable def hpRiem (x c a b : E) : E :=
  -fderiv ℝ M.Γ x a b c + fderiv ℝ M.Γ x b a c +
    M.Γ x b (M.Γ x a c) - M.Γ x a (M.Γ x b c)





/-- The precise primary-page mixed-tensor dictionary: HP(c,a,b) = -project(a,b)c. -/
theorem hpRiem_eq_neg_riem (x c a b : E) :
    M.hpRiem x c a b = -M.riem x a b c := by
  simp only [hpRiem, riem]
  abel







/-- Contracted input U is in HP's middle lower slot: H(A,U,B). -/
noncomputable def hpRiemOp (x a b : E) : E →ₗ[ℝ] E where
  toFun u := M.hpRiem x a u b
  map_add' u v := by
    simp only [hpRiem_eq_neg_riem]
    change -((M.riemOp x b a) (u + v)) =
      -((M.riemOp x b a) u) + -((M.riemOp x b a) v)
    rw [map_add, neg_add]
  map_smul' r u := by
    simp only [hpRiem_eq_neg_riem]
    change -((M.riemOp x b a) (r • u)) = r • -((M.riemOp x b a) u)
    simp



/-- Actual trace of the HP mixed curvature, not an assigned negative Ricci field. -/
noncomputable def hpRicci (x a b : E) : ℝ :=
  LinearMap.trace ℝ E (M.hpRiemOp x a b)









noncomputable def hpLoweredRiem (x d c a b : E) : ℝ :=
  M.hpG x d (M.hpRiem x c a b)















end LorentzMetricC2



variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)









end LorentzSpacetimeC2
end SingularityLab.Geometry


