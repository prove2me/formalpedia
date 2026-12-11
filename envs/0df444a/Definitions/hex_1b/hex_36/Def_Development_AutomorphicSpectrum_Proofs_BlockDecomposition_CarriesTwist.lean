-- Prove2me | Definitions.hex_1b.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CarriesTwist
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CarriesTwist
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-11T06:38:30.802882+00:00
-- url     : https://prove2.me/theorems/1b369276-d266-5a17-b2d6-4369cb4b83b7
-- title:
--   Carries Twist
-- statement:
--   Definitions and structural lemmas for Carries Twist, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CarriesTwist.lean

import Definitions.hex_7c.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InducedTensorMap
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation GlobalTheory.CompanionTheory.LimV
open scoped ContDiff
noncomputable section
namespace GlobalTheory.CompanionTheory.LimV
end GlobalTheory.CompanionTheory.LimV
end


