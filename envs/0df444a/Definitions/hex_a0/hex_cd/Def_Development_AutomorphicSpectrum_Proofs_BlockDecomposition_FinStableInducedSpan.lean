-- Prove2me | Definitions.hex_a0.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinStableInducedSpan
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinStableInducedSpan
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-11T06:12:16.396084+00:00
-- url     : https://prove2.me/theorems/a0cd0ed2-16dd-5e98-9ba1-8f99bdfefd4c
-- title:
--   Fin Stable Induced Span
-- statement:
--   Definitions and structural lemmas for Fin Stable Induced Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FinStableInducedSpan.lean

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
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {r s : ℕ}
end GlobalTheory.CompanionTheory.LimV
end


