-- Prove2me | Definitions.hex_86.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapacityEquivalence
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapacityEquivalence
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-08T02:10:08.997304+00:00
-- url     : https://prove2.me/theorems/86327ddf-9484-5c9d-a81d-e57ee50abd62
-- title:
--   Capacity Equivalence
-- statement:
--   Definitions and structural lemmas for Capacity Equivalence, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CapacityEquivalence.lean

import Mathlib
import Definitions.hex_e0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankPosOfLeaves
import Definitions.hex_6e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentreEnvelopingAlgebraCommuteRealLieSmoothing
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
open GlobalTheory.CompanionTheory.EGlue
namespace GlobalTheory.CompanionTheory.EGlue
end GlobalTheory.CompanionTheory.EGlue
end


