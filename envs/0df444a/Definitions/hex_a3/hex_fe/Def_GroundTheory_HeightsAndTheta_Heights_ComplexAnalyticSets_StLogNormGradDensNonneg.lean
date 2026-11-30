-- Prove2me | Definitions.hex_a3.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StLogNormGradDensNonneg
-- name    : GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StLogNormGradDensNonneg
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T00:59:15.130915+00:00
-- url     : https://prove2.me/theorems/a3fec4eb-fd0f-4c63-a610-7942a3c2fa9e
-- title:
--   St Log Norm Grad Dens Nonneg
-- statement:
--   Definitions and structural lemmas for St Log Norm Grad Dens Nonneg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/StLogNormGradDensNonneg.lean

import Mathlib
import Definitions.hex_81.hex_07.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PartsSt
import Definitions.hex_e7.hex_12.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StatementsCurrent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open ComplexSets ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A
noncomputable section
def LogNormGradDensNonneg.Statement : Prop :=
  ∀ (n e : ℕ) (h : HermNorm n) (s : (Fin (e + 1) → ℂ) → Fin n → ℂ) (y : Fin (e + 1) → ℂ)
    (v : (Fin (e + 1) → ℂ) → ℝ),
    AnalyticAt ℂ s y → s y ≠ 0 →
      0 ≤ gradDens (fun _ : Fin e => (fun x => Real.log (h.dualNorm x)) ∘ s) v v y
end
end GroundTheory.Heights₂.Heights


