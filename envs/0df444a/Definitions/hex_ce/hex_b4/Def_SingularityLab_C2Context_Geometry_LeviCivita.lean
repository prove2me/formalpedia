-- Prove2me | Definitions.hex_ce.hex_b4.Def_SingularityLab_C2Context_Geometry_LeviCivita
-- name    : SingularityLab_C2Context_Geometry_LeviCivita
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T02:02:07.12908+00:00
-- url     : https://prove2.me/theorems/ceb457ad-bac7-5b7f-b5f5-19b56a099231
-- title:
--   Koszul linear algebra for continuous bilinear metrics
-- statement:
--   The differentiated bilinear metric determines a continuous trilinear Koszul expression. This bundle defines the permutation and Koszul linear maps and supplies the derivative and evaluation identities needed to apply them.
--
--   These are algebraic and differentiation constructions used in the actual Christoffel connection.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/LeviCivita.lean, retained declarations within lines 30–64. Publication snapshot 71bfd054da07a745863f0e1afdb08415dc7d9966; intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/LeviCivita.lean#L30-L64. The GitHub mirror push remains a separate publication operation. Exact definitions and the necessary proved construction helpers are supplied in this bundle. This is definition/statement context, not the full proof transfer of the mission goals.

import Mathlib
import Definitions.hex_36.hex_22.Def_SingularityLab_C2Context_Geometry_Lorentz




-- nested continuous-multilinear-map types need one extra level of pending instance synthesis
set_option maxSynthPendingDepth 2

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `rot3L D u v w = D w u v`, a continuous linear operation on trilinear forms. -/
noncomputable def rot3L : (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  (compL ℝ E (E →L[ℝ] E →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ)
      (flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap) ∘L
    (flipₗᵢ ℝ E E (E →L[ℝ] ℝ)).toContinuousLinearEquiv.toContinuousLinearMap



/-- The Koszul operation: `koszulL D u v w = ½ (D u v w + D v u w − D w u v)`. -/
noncomputable def koszulL :
    (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ _ +
    (flipₗᵢ ℝ E E (E →L[ℝ] ℝ)).toContinuousLinearEquiv.toContinuousLinearMap - rot3L)

@[simp] theorem koszulL_apply (D : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (u v w : E) :
    koszulL D u v w = (1 / 2) * (D u v w + D v u w - D w u v) := by
  rfl

/-- Derivative of `y ↦ c y u v` for a bilinear-map valued `c`. -/
theorem hasFDerivAt_apply₂ {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {c : E → F →L[ℝ] G →L[ℝ] H} {c' : E →L[ℝ] F →L[ℝ] G →L[ℝ] H} {x : E}
    (hc : HasFDerivAt c c' x) (u : F) (v : G) :
    HasFDerivAt (fun y => c y u v) ((apply ℝ H v ∘L apply ℝ (G →L[ℝ] H) u) ∘L c') x := by
  have h := (apply ℝ H v ∘L apply ℝ (G →L[ℝ] H) u).hasFDerivAt.comp x hc
  exact h

theorem fderiv_apply₂ {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {c : E → F →L[ℝ] G →L[ℝ] H} {x : E} (hc : DifferentiableAt ℝ c x) (u : F) (v : G) (z : E) :
    fderiv ℝ (fun y => c y u v) x z = fderiv ℝ c x z u v := by
  rw [(hasFDerivAt_apply₂ hc.hasFDerivAt u v).fderiv]
  simp



namespace LorentzMetric













variable [FiniteDimensional ℝ E]

















end LorentzMetric

end SingularityLab.Geometry


