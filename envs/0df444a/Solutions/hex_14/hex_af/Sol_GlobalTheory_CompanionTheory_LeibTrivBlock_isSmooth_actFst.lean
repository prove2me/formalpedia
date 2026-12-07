-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeibTrivBlock.isSmooth_actFst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:51:13.238088+00:00
-- url     : https://prove2.me/submissions/6e2567ab-29db-49d4-a2a0-184ddfd660b8

import Mathlib
import Definitions.hex_7a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsingletonOfGiso
import Definitions.hex_5b.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiProductSingleFactorEquiv
import Definitions.hex_c7.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EGPgTrueEqLastIff
import Definitions.hex_cc.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictionProductRankZeroRight
import Theorems.hex_dd.hex_8d.Thm_GlobalTheory_SmGL_isSmooth_comp
import Theorems.hex_5f.hex_a0.Thm_GlobalTheory_SmGL_isSmooth_extTensor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibOrd
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeibTrivBlock
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.LeibTrivBlock
theorem _root_.solution {n : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {π₁ : Representation ℂ (GL (Fin n) k) V} {π₂ : Representation ℂ (GL (Fin 0) k) W}
    (h₁ : IsSmooth π₁) (h₂ : IsSmooth π₂) : IsSmooth (actFst π₁ π₂) :=
  isSmooth_comp (isSmooth_extTensor h₁ h₂) _ (by
    show Continuous fun g : GL (Fin n) k => (g, (1 : GL (Fin 0) k))
    exact continuous_id.prodMk continuous_const)
end GlobalTheory.CompanionTheory.LeibTrivBlock
