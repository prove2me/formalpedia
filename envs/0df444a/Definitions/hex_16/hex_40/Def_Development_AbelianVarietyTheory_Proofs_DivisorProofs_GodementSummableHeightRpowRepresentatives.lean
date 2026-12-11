-- Prove2me | Definitions.hex_16.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GodementSummableHeightRpowRepresentatives
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GodementSummableHeightRpowRepresentatives
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-11T06:10:12.169788+00:00
-- url     : https://prove2.me/theorems/1640d414-a607-506d-917b-ee0f45c7ad6d
-- title:
--   Godement Summable Height Rpow Representatives
-- statement:
--   Definitions and structural lemmas for Godement Summable Height Rpow Representatives, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GodementSummableHeightRpowRepresentatives.lean

import Mathlib
import Definitions.hex_90.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ScalesBy
import Definitions.hex_d4.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableHeightRpowParabolicCosetsStatement
import Definitions.hex_43.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrOfIsotropic
import Definitions.hex_a0.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicEisensteinSeriesRationalPointsPermuteTeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.ResLine GlobalTheory.ResidueEisenstein
open GlobalTheory.Doubling (absE)
namespace GlobalTheory.ResidueEisenstein
end GlobalTheory.ResidueEisenstein


