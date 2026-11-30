-- Prove2me | Definitions.hex_4f.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviAdjointOnChains
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviAdjointOnChains
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-30T15:53:46.456761+00:00
-- url     : https://prove2.me/theorems/4f54dca4-3ac0-5f60-a952-51824b94781d
-- title:
--   Levi Adjoint On Chains
-- statement:
--   Definitions and structural lemmas for Levi Adjoint On Chains, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviAdjointOnChains.lean

import Mathlib
import Definitions.hex_b9.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_InjectiveDecompositionAction
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_1a.hex_f8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialBoundedSupport
import Definitions.hex_92.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwLMulSelf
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
namespace GlobalTheory.CompanionTheory.LvChainAdj
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
def ip (x z : Cq n V) : ℂ := ∑ A, ⟪x A, z A⟫_ℂ
end GlobalTheory.CompanionTheory.LvChainAdj


