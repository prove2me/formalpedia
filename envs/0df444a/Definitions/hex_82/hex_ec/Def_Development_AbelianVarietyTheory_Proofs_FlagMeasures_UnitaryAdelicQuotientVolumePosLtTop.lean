-- Prove2me | Definitions.hex_82.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryAdelicQuotientVolumePosLtTop
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryAdelicQuotientVolumePosLtTop
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T01:49:10.670484+00:00
-- url     : https://prove2.me/theorems/82ecfba3-1cfb-51ce-94fd-bda13f2590d5
-- title:
--   Unitary Adelic Quotient Volume Pos Lt Top
-- statement:
--   Definitions and structural lemmas for Unitary Adelic Quotient Volume Pos Lt Top, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryAdelicQuotientVolumePosLtTop.lean

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_e8.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermVolumeRatioSameKindOfVolumeRatioInductionStatement
import Definitions.hex_64.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RankTwoDefiniteUnimodularHermitianClassBoundStatement
import Definitions.hex_48.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeftQuotientCovolumeEqFundamentalDomainInterStatement
import Definitions.hex_e3.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryGaugeVolumeLeClassNumberDefiniteStatement
import Definitions.hex_03.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RiemannianHaarGaugeExistsPosUniqueStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
namespace GlobalTheory.FlagMeas
end GlobalTheory.FlagMeas


