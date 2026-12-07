-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SplitSwap.sum_eq_hint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:49:44.881773+00:00
-- url     : https://prove2.me/submissions/b8ad535d-f4da-4b6d-b407-b872e560a1e4

import Mathlib
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_94.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralEqSumSmallerLevelStatement
import Definitions.hex_db.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralTwistedConjInvariant
import Definitions.hex_24.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PLocPrjGOfNotMem
import Definitions.hex_98.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousInvolutiveLocalTransposeInverse
import Definitions.hex_76.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalSupportFacts
import Definitions.hex_1e.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeIntegralFiniteSumStatement
import Definitions.hex_ea.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDiagonalDoubleCosetsStatement
import Definitions.hex_45.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactPartDiagonalMapStatement
import Definitions.hex_13.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCompactConjugacyTransversalStatement
import Definitions.hex_a8.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeConvolutionSupportStatement
import Definitions.hex_74.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelIndexNeZeroOfOpenLeStatement
import Definitions.hex_86.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SwapTwistedCentralizerDiagonalStatement
import Definitions.hex_bd.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedOrbitalSwapConvolution
import Theorems.hex_dc.hex_66.Thm_GlobalTheory_CompanionTheory_SplitSwap_sum_reindex
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_8b.hex_88.Thm_GlobalTheory_T_hecke_integral_finite_sum
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BCT PositivityTheory.Rg.BcB.G8.Fin
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitSwap
open scoped Pointwise
variable {H : Type} [Group H]
local notation "dg" => (MonoidHom.prod (MonoidHom.id H) (MonoidHom.id H))
local notation "sw" => (MulEquiv.toMonoidHom (MulEquiv.prodComm : H × H ≃* H × H))
variable [TopologicalSpace H]
namespace GlobalTheory.CompanionTheory.SplitSwap
theorem _root_.solution (K L : Subgroup H) (N x : H) (f₁ f₂ : H → ℂ) (hLK : L ≤ K) (hidx : L.relIndex K ≠ 0)
    (h₁ : IsHecke L f₁) (h₂ : IsHecke L f₂) :
    ∑ᶠ p : H ⧸ L, FF N f₁ f₂ (x, p.out) =
      ((L.relIndex K : ℕ) : ℂ) * hint K fun z => f₁ z * f₂ (z⁻¹ * (x⁻¹ * N * x)) := by
  rw [GlobalTheory.T.hecke_integral_finite_sum H K L _ hLK hidx, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hidx), one_mul]
  · exact sum_reindex L N x f₁ f₂ h₁ h₂
  · intro l hl z
    have e : (z * l)⁻¹ * (x⁻¹ * N * x) = l⁻¹ * (z⁻¹ * (x⁻¹ * N * x)) := by group
    show f₁ (z * l) * f₂ ((z * l)⁻¹ * (x⁻¹ * N * x)) = f₁ z * f₂ (z⁻¹ * (x⁻¹ * N * x))
    rw [e, (h₁.2 _ hl _).2, (h₂.2 _ (L.inv_mem hl) _).1]
end GlobalTheory.CompanionTheory.SplitSwap
