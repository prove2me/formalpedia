-- Prove2me | Definitions.hex_0b.hex_d1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_GRDual
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_GRDual
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T16:06:56.262138+00:00
-- url     : https://prove2.me/theorems/0bd18486-4f38-581f-b33c-ba810e8b94ab
-- title:
--   GRDual
-- statement:
--   Definitions and structural lemmas for GRDual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/GRDual.lean

import Definitions.hex_80.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_Smoothing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix UpperTheory.V.KT UpperTheory.V.KL
open scoped ComplexOrder
namespace PositivityTheory.KB.SmoothPartitionUnityBasic
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
attribute [local irreducible] lam ret term
end PositivityTheory.KB.SmoothPartitionUnityBasic
end


