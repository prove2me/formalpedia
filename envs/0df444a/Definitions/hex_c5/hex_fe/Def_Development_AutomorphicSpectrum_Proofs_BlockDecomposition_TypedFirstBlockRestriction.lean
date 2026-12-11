-- Prove2me | Definitions.hex_c5.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TypedFirstBlockRestriction
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TypedFirstBlockRestriction
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-11T06:33:04.641181+00:00
-- url     : https://prove2.me/theorems/c5fe551b-6e7a-587d-b430-a3e6d4fa6425
-- title:
--   Typed First Block Restriction
-- statement:
--   Definitions and structural lemmas for Typed First Block Restriction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TypedFirstBlockRestriction.lean

import Mathlib
import Definitions.hex_7c.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinStable
import Definitions.hex_b8.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommuteRtOfMemZalg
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
namespace GlobalTheory.CompanionTheory.LimV.SliceL
end GlobalTheory.CompanionTheory.LimV.SliceL
end


