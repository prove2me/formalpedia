-- Prove2me | Definitions.hex_d8.hex_16.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorWeightedBesselGap
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorWeightedBesselGap
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T15:18:35.037354+00:00
-- url     : https://prove2.me/theorems/d816f1e7-245a-51c1-b42a-45c52da5df11
-- title:
--   Tensor Weighted Bessel Gap
-- statement:
--   Definitions and structural lemmas for Tensor Weighted Bessel Gap, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/TensorWeightedBesselGap.lean

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_20.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorWeightedBesselSumStatement
import Definitions.hex_bb.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselFunctionLocalityInvariantFactorFiniteSumStatement
import Definitions.hex_51.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselSettingGapDecayStatement
import Definitions.hex_17.hex_25.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MirrorDecomposition_HpkRowEsI
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
namespace GlobalTheory.BesselPieri
end GlobalTheory.BesselPieri


