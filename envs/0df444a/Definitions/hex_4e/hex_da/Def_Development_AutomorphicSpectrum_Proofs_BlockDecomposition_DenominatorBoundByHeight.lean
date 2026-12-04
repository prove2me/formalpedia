-- Prove2me | Definitions.hex_4e.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DenominatorBoundByHeight
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DenominatorBoundByHeight
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T23:28:32.599936+00:00
-- url     : https://prove2.me/theorems/4edafd41-6420-527c-bc21-9459b15f20f3
-- title:
--   Denominator Bound By Height
-- statement:
--   Definitions and structural lemmas for Denominator Bound By Height, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DenominatorBoundByHeight.lean

import Mathlib
import Definitions.hex_53.hex_b3.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HypothesesE
import Definitions.hex_ef.hex_5f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_UnfoldC
import Definitions.hex_e6.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EmbBar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open GlobalTheory.Doubling (absE)
open GlobalTheory.CompanionTheory.GodementH
noncomputable section
namespace GlobalTheory.CompanionTheory.GodementH.Den
end GlobalTheory.CompanionTheory.GodementH.Den
end


