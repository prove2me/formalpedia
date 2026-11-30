-- Prove2me | Definitions.hex_c7.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_SetLIntegralPreimageMulLeft
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_SetLIntegralPreimageMulLeft
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T16:07:53.445124+00:00
-- url     : https://prove2.me/theorems/c786623a-9d67-5fe4-894d-93835cf0b714
-- title:
--   Set LIntegral Preimage Mul Left
-- statement:
--   Definitions and structural lemmas for Set LIntegral Preimage Mul Left, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/SetLIntegralPreimageMulLeft.lean

import Definitions.hex_83.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_InstLCSL
import Definitions.hex_3b.hex_e4.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Unimodular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL GroundTheory.Automorphic
open scoped ENNReal Pointwise
namespace PositivityTheory.KB.MomentRationality.Assem
section General
variable {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G]
end General
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
end PositivityTheory.KB.MomentRationality.Assem
namespace PositivityTheory.KB
open MomentRationality MomentRationality.Assem
end PositivityTheory.KB
end


