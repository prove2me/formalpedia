-- Prove2me | Definitions.hex_d1.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_GbGSmooth
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_GbGSmooth
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T16:06:46.265895+00:00
-- url     : https://prove2.me/theorems/d1f9a8cc-f14a-55e6-bb08-be31140cae06
-- title:
--   Gb GSmooth
-- statement:
--   Definitions and structural lemmas for Gb GSmooth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/GbGSmooth.lean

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
def gb_g (s : ℝ) : ℝ := 1 / 2 + (s - 1 / 2) * Real.smoothTransition (2 * s - 1)
end PositivityTheory.KB.SmoothPartitionUnityBasic
end


