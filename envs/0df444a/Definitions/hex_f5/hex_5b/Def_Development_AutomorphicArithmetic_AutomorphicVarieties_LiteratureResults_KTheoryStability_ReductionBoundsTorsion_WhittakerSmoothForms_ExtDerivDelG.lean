-- Prove2me | Definitions.hex_f5.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_ExtDerivDelG
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_ExtDerivDelG
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T16:08:54.764867+00:00
-- url     : https://prove2.me/theorems/f55b6357-2a74-51e2-89dc-19f226da5e86
-- title:
--   Ext Deriv Del G
-- statement:
--   Definitions and structural lemmas for Ext Deriv Del G, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/WhittakerSmoothForms/ExtDerivDelG.lean

import Definitions.hex_bb.hex_9a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_Smooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace PositivityTheory.KB.WhittakerCocycle
set_option linter.unusedSectionVars false
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Γ : Type} [Group Γ]
variable (U : Set V) (A : Γ →* (V →L[ℝ] V)) (φ : V → ℝ)
end PositivityTheory.KB.WhittakerCocycle
end


