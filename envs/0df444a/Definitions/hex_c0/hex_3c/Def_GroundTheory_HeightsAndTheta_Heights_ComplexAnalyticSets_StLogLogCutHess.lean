-- Prove2me | Definitions.hex_c0.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StLogLogCutHess
-- name    : GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StLogLogCutHess
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T23:54:10.382775+00:00
-- url     : https://prove2.me/theorems/c03c4286-e03a-4a1e-88fa-20f58817db40
-- title:
--   St Log Log Cut Hess
-- statement:
--   Definitions and structural lemmas for St Log Log Cut Hess, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/StLogLogCutHess.lean

import Mathlib
import Definitions.hex_cc.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StLogLogCut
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
open MvPolynomial ReciprocityTheory.AnForm
noncomputable section
def LogLogCutHess.Statement : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ (m : ℕ) (Q : MvPolynomial (Fin m) ℂ) (k : ℕ) (y : Fin m → ℂ), ∃ a b : ℝ,
    |a| ≤ K / ((k : ℝ) + 1) * tubeWeight Q y ∧ |b| ≤ K / ((k : ℝ) + 1) * tubeWeight Q y ∧
    hessC (logLogCut Q k) y = (a : ℂ) • hessC (fun z => logAbsSq Q z ^ 2 / 2) y ∧
    hessC (fun z => logLogCut Q k z ^ 2 / 2) y = (b : ℂ) • hessC (fun z => logAbsSq Q z ^ 2 / 2) y
end
end GroundTheory.Heights₂.Heights


