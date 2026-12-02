-- Prove2me | Definitions.hex_04.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MassBoundOfTamagawaUnitary
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MassBoundOfTamagawaUnitary
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T13:37:06.596745+00:00
-- url     : https://prove2.me/theorems/045f83fd-86de-5b12-a67e-dd3f3cd947c1
-- title:
--   Mass Bound Of Tamagawa Unitary
-- statement:
--   Definitions and structural lemmas for Mass Bound Of Tamagawa Unitary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MassBoundOfTamagawaUnitary.lean

import Mathlib
import Definitions.hex_26.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstMeasurableSpaceRealSU
import Definitions.hex_d1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovolumeRealSpecialUnitaryEqFlagDomainMassStatement
import Definitions.hex_99.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaTermTsumLeTwo
import Definitions.hex_2f.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetEqOneUnitaryPrincipalCongruenceLevelThreeStatement
import Definitions.hex_24.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryDetIsTAStatement
import Definitions.hex_f7.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivalenceGeneratedTorusRelStatement
import Definitions.hex_86.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFramesStrongApproximationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up
open scoped ENNReal
namespace GlobalTheory.UCls
end GlobalTheory.UCls


