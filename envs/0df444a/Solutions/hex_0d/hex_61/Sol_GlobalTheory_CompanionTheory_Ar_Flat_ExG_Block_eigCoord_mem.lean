-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.ExG.Block.eigCoord_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:53:16.636239+00:00
-- url     : https://prove2.me/submissions/66b81ce1-c632-470a-b8a5-ab146e81152a

import Mathlib
import Definitions.hex_66.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigCoordApply
import Definitions.hex_0f.hex_79.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjSumSumEmbeddingsEqTrace
import Definitions.hex_5e.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CmTypePolynomialVanishingCriterion
import Theorems.hex_d7.hex_7f.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExG_eigCoord_apply
import Theorems.hex_b0.hex_0b.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_eigProj_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal
open NumberField GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExG
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExG GlobalTheory.CompanionTheory.Ar.Flat.ExG.Block
variable {E : Type} [Field E] [NumberField E] {C : Type} [Field C] {w : Valuation C ℝ≥0}
variable {M : Type} [AddCommGroup M] [Module C M] [Module w.valuationSubring M]
  [IsScalarTower w.valuationSubring C M] {ρ : 𝓞 E →+* Module.End C M}
  {X : Submodule w.valuationSubring M} {N : ℕ} {t : Fin N → M}
namespace GlobalTheory.CompanionTheory.Ar.Flat.ExG.Block
theorem _root_.solution (s : E →+* C) (v : Fin N → C) : eigCoord ρ t s v ∈ HT.eigSp ρ s := by
  rw [eigCoord_apply]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (HT.LatBasic.eigProj_mem ρ s _)
end GlobalTheory.CompanionTheory.Ar.Flat.ExG.Block
