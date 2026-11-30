-- Prove2me | Definitions.hex_51.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HsOpIntegralRankOne
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HsOpIntegralRankOne
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-30T15:57:16.527686+00:00
-- url     : https://prove2.me/theorems/510c576d-91d4-5e18-9890-6d4c32be07b2
-- title:
--   Hs Op Integral Rank One
-- statement:
--   Definitions and structural lemmas for Hs Op Integral Rank One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HsOpIntegralRankOne.lean

import Definitions.hex_ab.hex_62.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_HlamStable
import Definitions.hex_94.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KSchur
import Definitions.hex_8d.hex_6b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_DecPos
import Definitions.hex_84.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PhiFacts
import Definitions.hex_8b.hex_f6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_SumNormAdjointSqEqHsOp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped InnerProductSpace ComplexOrder
namespace GlobalTheory.CompanionTheory.HsPsProof
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 PositivityTheory.RgFd
section General
variable {K V : Type*} [TopologicalSpace K] [T2Space K] [CompactSpace K] [SecondCountableTopology K]
  [MeasurableSpace K] [BorelSpace K] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [CompleteSpace V]
end General
variable {n : ℕ} {ε : Fin n → Bool}
end GlobalTheory.CompanionTheory.HsPsProof


