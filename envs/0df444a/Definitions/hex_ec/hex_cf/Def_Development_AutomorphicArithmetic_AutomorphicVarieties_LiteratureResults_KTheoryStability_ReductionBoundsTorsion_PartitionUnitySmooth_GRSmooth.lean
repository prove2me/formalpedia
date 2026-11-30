-- Prove2me | Definitions.hex_ec.hex_cf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_GRSmooth
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_GRSmooth
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T16:07:14.81354+00:00
-- url     : https://prove2.me/theorems/eccf8ba9-077a-5d1c-bdb9-5f27ab14fc6c
-- title:
--   GRSmooth
-- statement:
--   Definitions and structural lemmas for GRSmooth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/GRSmooth.lean

import Definitions.hex_80.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_Smoothing
import Definitions.hex_3f.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Locfin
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
end PositivityTheory.KB.SmoothPartitionUnityBasic
end


