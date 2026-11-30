-- Prove2me | Definitions.hex_79.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveUnipotentOfRestriction
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveUnipotentOfRestriction
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-30T15:59:11.844916+00:00
-- url     : https://prove2.me/theorems/79f1d56f-d012-5aa6-8501-214c747792a1
-- title:
--   Injective Unipotent Of Restriction
-- statement:
--   Definitions and structural lemmas for Injective Unipotent Of Restriction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InjectiveUnipotentOfRestriction.lean

import Mathlib
import Definitions.hex_b9.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_InjectiveDecompositionAction
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_1a.hex_f8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialBoundedSupport
import Definitions.hex_d2.hex_c4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FiniteDimInvariantSubspaceAdjointPair
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistsOrderedCreationList
import Definitions.hex_92.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwLMulSelf
import Definitions.hex_ea.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviCommuteUnipotentBoundaryStatement
import Definitions.hex_52.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviAdjointOnChainsStatement
import Definitions.hex_74.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFiniteLeviStableChainsStatement
import Definitions.hex_eb.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviRaisingKillsTopChainStatement
import Definitions.hex_26.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundaryProdCreationLeviChainsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.LvChain
open CompanionTheory.D.LK (Pos)
open scoped InnerProductSpace
noncomputable section
namespace GlobalTheory.CompanionTheory.LvChain
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
end GlobalTheory.CompanionTheory.LvChain
namespace GlobalTheory.CompanionTheory.LvChain
end GlobalTheory.CompanionTheory.LvChain


