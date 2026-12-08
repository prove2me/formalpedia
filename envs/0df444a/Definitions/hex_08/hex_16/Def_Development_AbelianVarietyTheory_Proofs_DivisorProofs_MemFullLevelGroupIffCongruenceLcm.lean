-- Prove2me | Definitions.hex_08.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemFullLevelGroupIffCongruenceLcm
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemFullLevelGroupIffCongruenceLcm
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-08T00:15:09.369947+00:00
-- url     : https://prove2.me/theorems/08166bda-2355-5fce-92c6-8a835a84335a
-- title:
--   Mem Full Level Group Iff Congruence Lcm
-- statement:
--   Definitions and structural lemmas for Mem Full Level Group Iff Congruence Lcm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemFullLevelGroupIffCongruenceLcm.lean

import Mathlib
import Definitions.hex_38.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FirstIndexEqOfUnfolded
import Definitions.hex_f3.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualTr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
namespace GlobalTheory.EqCovol.FullLevel
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end GlobalTheory.EqCovol.FullLevel


