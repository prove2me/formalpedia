-- Prove2me | Definitions.hex_c0.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CtGrowth
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CtGrowth
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T21:03:21.894215+00:00
-- url     : https://prove2.me/theorems/c0c722a1-7c24-5227-93db-d27ab5f4f86c
-- title:
--   Ct Growth
-- statement:
--   Definitions and structural lemmas for Ct Growth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CtGrowth.lean

import Definitions.hex_30.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneMemGoodCT
import Definitions.hex_c0.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartUnipotentFderivContinuousOn
import Definitions.hex_0f.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsGrowthUniform
import Definitions.hex_56.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspidalLieActionOfIsCuspForm
import Definitions.hex_f0.hex_70.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AdlEqZeroOfMemNbhd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin
noncomputable section
namespace GlobalTheory.CompanionTheory.CTFin.Growth
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a r : ℕ}
end GlobalTheory.CompanionTheory.CTFin.Growth
end


