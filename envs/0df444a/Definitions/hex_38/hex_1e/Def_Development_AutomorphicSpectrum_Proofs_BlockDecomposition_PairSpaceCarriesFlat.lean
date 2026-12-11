-- Prove2me | Definitions.hex_38.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairSpaceCarriesFlat
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairSpaceCarriesFlat
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-11T05:44:54.1335+00:00
-- url     : https://prove2.me/theorems/381efe32-15b7-514e-b9a6-da53c1887e2a
-- title:
--   Pair Space Carries Flat
-- statement:
--   Definitions and structural lemmas for Pair Space Carries Flat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PairSpaceCarriesFlat.lean

import Definitions.hex_7c.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinStable
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
section PairCarry
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
end PairCarry
end GlobalTheory.CompanionTheory.LimV
end


