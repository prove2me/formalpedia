-- Prove2me | Definitions.hex_e6.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorLimit
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorLimit
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T01:14:08.138341+00:00
-- url     : https://prove2.me/theorems/e60a13e8-b6ef-5eed-afe7-6b1ad868a30f
-- title:
--   Factor Limit
-- statement:
--   Definitions and structural lemmas for Factor Limit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FactorLimit.lean

import Mathlib
import Definitions.hex_e0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankPosOfLeaves
import Definitions.hex_dc.hex_40.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MultisetSeparation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation
open GlobalTheory.CompanionTheory.EGlue
namespace GlobalTheory.CompanionTheory.EGlue.FactorLimProof
end GlobalTheory.CompanionTheory.EGlue.FactorLimProof


