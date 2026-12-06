-- Prove2me | Definitions.hex_50.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorInduction
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorInduction
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T01:13:18.951126+00:00
-- url     : https://prove2.me/theorems/50a424f4-aaa5-5501-81c7-6ee1e3f55f99
-- title:
--   Factor Induction
-- statement:
--   Definitions and structural lemmas for Factor Induction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FactorInduction.lean

import Mathlib
import Definitions.hex_e0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankPosOfLeaves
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
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation
namespace GlobalTheory.CompanionTheory.EGlue
end GlobalTheory.CompanionTheory.EGlue
end


