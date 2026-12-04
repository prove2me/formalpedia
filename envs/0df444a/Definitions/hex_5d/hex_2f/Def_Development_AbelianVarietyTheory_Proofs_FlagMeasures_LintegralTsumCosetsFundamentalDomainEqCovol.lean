-- Prove2me | Definitions.hex_5d.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralTsumCosetsFundamentalDomainEqCovol
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralTsumCosetsFundamentalDomainEqCovol
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T23:27:40.602094+00:00
-- url     : https://prove2.me/theorems/5d2fc16e-60bf-5b33-b242-9f62bb514832
-- title:
--   Lintegral Tsum Cosets Fundamental Domain Eq Covol
-- statement:
--   Definitions and structural lemmas for Lintegral Tsum Cosets Fundamental Domain Eq Covol, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralTsumCosetsFundamentalDomainEqCovol.lean

import Mathlib
import Definitions.hex_d5.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFinEmb
import Definitions.hex_a1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeftQuotientCovolumeEqMeasureInterFundamentalDom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean GlobalTheory.StabUnfold
open scoped TensorProduct
namespace GlobalTheory.StabUnfold
end GlobalTheory.StabUnfold


