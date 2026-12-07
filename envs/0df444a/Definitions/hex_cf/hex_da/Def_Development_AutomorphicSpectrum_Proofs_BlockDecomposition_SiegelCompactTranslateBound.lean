-- Prove2me | Definitions.hex_cf.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelCompactTranslateBound
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelCompactTranslateBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T10:31:22.455142+00:00
-- url     : https://prove2.me/theorems/cfda67dd-3d53-5829-84a0-69be99c7063f
-- title:
--   Siegel Compact Translate Bound
-- statement:
--   Definitions and structural lemmas for Siegel Compact Translate Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SiegelCompactTranslateBound.lean

import Mathlib
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_f8.hex_9b.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelPar
import Definitions.hex_a6.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfIsIntegralMulOfSmall
import Definitions.hex_72.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GoodConstOfAniso
import Definitions.hex_e9.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumFrameIdem
import Definitions.hex_e1.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusArchimedeanFrameActionStatement
import Definitions.hex_c8.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeFrameWeightRatioBoundStatement
import Definitions.hex_2a.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MinimalParabolicFrameBlockZeroStatement
import Definitions.hex_07.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactFiniteAdelicDenominatorStatement
import Definitions.hex_a2.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameBlockZeroStabilizesFlagStatement
import Definitions.hex_58.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdeleSplitSndDiagonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RapidDecay
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal
namespace GlobalTheory.CompanionTheory.FlagKey
variable {r : ℕ}
end GlobalTheory.CompanionTheory.FlagKey
end


