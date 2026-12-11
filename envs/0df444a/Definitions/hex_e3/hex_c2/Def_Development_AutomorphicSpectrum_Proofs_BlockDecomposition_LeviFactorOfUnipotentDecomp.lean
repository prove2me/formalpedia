-- Prove2me | Definitions.hex_e3.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviFactorOfUnipotentDecomp
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviFactorOfUnipotentDecomp
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-11T05:57:51.656601+00:00
-- url     : https://prove2.me/theorems/e3c2b3a6-8d8c-5bcf-bdfa-3a2b1044caea
-- title:
--   Levi Factor Of Unipotent Decomp
-- statement:
--   Definitions and structural lemmas for Levi Factor Of Unipotent Decomp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviFactorOfUnipotentDecomp.lean

import Definitions.hex_7c.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InducedTensorMap
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation GlobalTheory.CompanionTheory.LimV
open scoped ContDiff
namespace GlobalTheory.CompanionTheory.LimV.LeviCf
end GlobalTheory.CompanionTheory.LimV.LeviCf
end


