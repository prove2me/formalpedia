-- Prove2me | Definitions.hex_fd.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairSlices
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairSlices
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T01:13:38.120064+00:00
-- url     : https://prove2.me/theorems/fddb7121-db49-5e7d-94c4-0eca440160c5
-- title:
--   Pair Slices
-- statement:
--   Definitions and structural lemmas for Pair Slices, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PairSlices.lean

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
open GlobalTheory.CompanionTheory.EGlue
namespace GlobalTheory.CompanionTheory.EGlue.PairSl
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
end GlobalTheory.CompanionTheory.EGlue.PairSl
namespace GlobalTheory.CompanionTheory.EGlue
end GlobalTheory.CompanionTheory.EGlue
end


