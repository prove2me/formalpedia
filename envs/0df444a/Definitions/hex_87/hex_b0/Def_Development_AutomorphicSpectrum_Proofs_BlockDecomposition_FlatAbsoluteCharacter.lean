-- Prove2me | Definitions.hex_87.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatAbsoluteCharacter
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatAbsoluteCharacter
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-11T05:14:13.576666+00:00
-- url     : https://prove2.me/theorems/87b0740c-dbac-5d7a-bd68-00444e9e83ad
-- title:
--   Flat Absolute Character
-- statement:
--   Definitions and structural lemmas for Flat Absolute Character, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlatAbsoluteCharacter.lean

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
open GlobalTheory.Mem.Chr.CharModel
section
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
end
end GlobalTheory.CompanionTheory.LimV
end


