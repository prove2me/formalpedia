-- Prove2me | Definitions.hex_1b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_IntegrableOnSimp
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_IntegrableOnSimp
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T15:43:21.83625+00:00
-- url     : https://prove2.me/theorems/1b858780-7996-563b-aa2a-ab8dbc09e6df
-- title:
--   Integrable On Simp
-- statement:
--   Definitions and structural lemmas for Integrable On Simp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/WhittakerSmoothForms/IntegrableOnSimp.lean

import Definitions.hex_dd.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_SimplexMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace PositivityTheory.KB.WhittakerCocycle
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
def simp' (q : ℕ) : Set (Fin q → ℝ) := {t | (∀ j, 0 ≤ t j) ∧ ∑ j, t j ≤ 1}
end PositivityTheory.KB.WhittakerCocycle
end


