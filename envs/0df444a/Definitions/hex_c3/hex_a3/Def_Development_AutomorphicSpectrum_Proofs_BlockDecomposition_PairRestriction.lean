-- Prove2me | Definitions.hex_c3.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairRestriction
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairRestriction
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T17:47:33.3665+00:00
-- url     : https://prove2.me/theorems/c3a38b5c-c3e1-5607-a86b-d611a3e00e16
-- title:
--   Pair Restriction
-- statement:
--   Definitions and structural lemmas for Pair Restriction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PairRestriction.lean

import Mathlib
import Definitions.hex_e0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankPosOfLeaves
import Definitions.hex_c4.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemProdSpanInf
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation GlobalTheory.CompanionTheory.LimV
namespace GlobalTheory.CompanionTheory.EGlue.Restrict
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
end GlobalTheory.CompanionTheory.EGlue.Restrict
namespace GlobalTheory.CompanionTheory.EGlue
end GlobalTheory.CompanionTheory.EGlue
end


