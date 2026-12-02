-- Prove2me | Definitions.hex_58.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GroupActionHaarScalingContinuous
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_GroupActionHaarScalingContinuous
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T10:35:40.83418+00:00
-- url     : https://prove2.me/theorems/58f5cedf-a554-5be7-9e2c-a2e60bcf911c
-- title:
--   Group Action Haar Scaling Continuous
-- statement:
--   Definitions and structural lemmas for Group Action Haar Scaling Continuous, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GroupActionHaarScalingContinuous.lean

import Mathlib
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ProjectiveSpaceOverSpec
import Definitions.hex_28.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleModelOfIsColimit
import Definitions.hex_6e.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIndEtaleOverEtaleOfIsIndEtale
import Definitions.hex_57.hex_48.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIndEtaleTensorProductLeft
import Definitions.hex_fb.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIndEtaleAlgebraOfStrictlyHenselianEtaleStalkAf
import Definitions.hex_a1.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStrictHenselisationOfDirectedUnion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits
open scoped TensorProduct
namespace GlobalTheory.IndEtaleComp
end GlobalTheory.IndEtaleComp


