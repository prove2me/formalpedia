-- Prove2me | Definitions.hex_09.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NsubCocompact
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_NsubCocompact
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T02:59:30.363737+00:00
-- url     : https://prove2.me/theorems/09f20ec2-c671-4115-aaca-a78d9a540d38
-- title:
--   Nsub Cocompact
-- statement:
--   Definitions and structural lemmas for Nsub Cocompact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NsubCocompact.lean

import Mathlib
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CocompactOfMemIffAdelic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.UnipFlagCore
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Matrix
open scoped TensorProduct ENNReal
end GlobalTheory.UnipFlagCore


