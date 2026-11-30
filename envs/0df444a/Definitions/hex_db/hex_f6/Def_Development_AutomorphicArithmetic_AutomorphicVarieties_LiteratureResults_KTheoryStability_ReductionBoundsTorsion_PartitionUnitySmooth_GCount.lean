-- Prove2me | Definitions.hex_db.hex_f6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_GCount
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_GCount
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T16:07:52.572955+00:00
-- url     : https://prove2.me/theorems/dbf60652-02a5-5a17-a870-c832957cff3f
-- title:
--   GCount
-- statement:
--   Definitions and structural lemmas for GCount, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/GCount.lean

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
namespace PositivityTheory.KB.SmoothPartitionUnityBasic
namespace GeodesicCounting
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
end GeodesicCounting
end PositivityTheory.KB.SmoothPartitionUnityBasic
end


