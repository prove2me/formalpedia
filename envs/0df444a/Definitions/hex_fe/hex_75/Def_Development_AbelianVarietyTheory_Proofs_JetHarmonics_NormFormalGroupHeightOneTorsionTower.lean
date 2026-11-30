-- Prove2me | Definitions.hex_fe.hex_75.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormFormalGroupHeightOneTorsionTower
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormFormalGroupHeightOneTorsionTower
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T22:08:05.184017+00:00
-- url     : https://prove2.me/theorems/fe75fa26-841b-499a-a2ce-b7f850c95916
-- title:
--   Norm Formal Group Height One Torsion Tower
-- statement:
--   Definitions and structural lemmas for Norm Formal Group Height One Torsion Tower, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NormFormalGroupHeightOneTorsionTower.lean

import Mathlib
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_15.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvPowerSeriesIntegralBoundedClosureStatement
import Definitions.hex_6f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PowerSeriesEvalTsumUnitDiscPropertiesStatement
import Definitions.hex_59.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormCoeffIntegralPowerSeriesLeProdZerosStatement
import Definitions.hex_95.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FormalGroupNatMulSeriesPropertiesStatement
import Definitions.hex_7e.hex_64.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FormalGroupTorsionTowerExactOrderStatement
import Definitions.hex_ba.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FormalGroupNatMulSeriesEvalOpenDiscPropertiesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ConvSer
namespace GlobalTheory.ConvSer.TowerNorm
section
variable {K : Type} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
end
end GlobalTheory.ConvSer.TowerNorm


