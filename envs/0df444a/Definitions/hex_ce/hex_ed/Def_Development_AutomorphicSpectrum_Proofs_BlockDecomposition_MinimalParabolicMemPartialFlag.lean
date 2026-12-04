-- Prove2me | Definitions.hex_ce.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MinimalParabolicMemPartialFlag
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MinimalParabolicMemPartialFlag
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T21:05:54.214483+00:00
-- url     : https://prove2.me/theorems/ceed0291-e196-56fa-b693-8e51900a347a
-- title:
--   Minimal Parabolic Mem Partial Flag
-- statement:
--   Definitions and structural lemmas for Minimal Parabolic Mem Partial Flag, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MinimalParabolicMemPartialFlag.lean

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


