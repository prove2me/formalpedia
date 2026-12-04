-- Prove2me | Definitions.hex_dc.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalConstantTermSmall
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalConstantTermSmall
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T21:03:41.322999+00:00
-- url     : https://prove2.me/theorems/dc42c109-00e9-5f74-8ad8-5cbe026d8335
-- title:
--   Cuspidal Constant Term Small
-- statement:
--   Definitions and structural lemmas for Cuspidal Constant Term Small, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspidalConstantTermSmall.lean

import Mathlib
import Definitions.hex_72.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GoodConstOfAniso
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
open scoped TensorProduct NNReal ENNReal Topology
namespace GlobalTheory.CompanionTheory.RapidDecay
end GlobalTheory.CompanionTheory.RapidDecay
end


