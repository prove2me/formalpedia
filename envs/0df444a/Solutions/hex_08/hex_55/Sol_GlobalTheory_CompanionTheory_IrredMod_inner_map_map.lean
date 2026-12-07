-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IrredMod.inner_map_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:28:47.683044+00:00
-- url     : https://prove2.me/submissions/7664d923-909b-4410-ba0e-d4b88d017596

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_36.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalKTypeFiniteStatement
import Definitions.hex_1d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsOpenIsCompact
import Definitions.hex_17.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleCuspidalFormL2Mem
import Theorems.hex_9e.hex_09.Thm_GlobalTheory_AutMult_inner_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IrredMod
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] {K : Type*} [Group K]
namespace GlobalTheory.CompanionTheory.IrredMod
theorem _root_.solution (π : K →* (X →L[ℂ] X)) (hn : ∀ g v, ‖π g v‖ = ‖v‖) (g : K) (v w : X) :
    ⟪π g v, π g w⟫_ℂ = ⟪v, w⟫_ℂ :=
  (⟨(π g : X →ₗ[ℂ] X), hn g⟩ : X →ₗᵢ[ℂ] X).inner_map_map v w
end GlobalTheory.CompanionTheory.IrredMod
