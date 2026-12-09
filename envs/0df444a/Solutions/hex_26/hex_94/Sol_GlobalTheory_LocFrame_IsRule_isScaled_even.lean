-- Prove2me | solution 1 for GlobalTheory.LocFrame.IsRule.isScaled_even
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T17:39:20.256386+00:00
-- url     : https://prove2.me/submissions/c2737e21-c0dc-4234-9e66-d59ec0d1c864

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_4c.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_StandardOrderExtendedBasisApplyLowBlock
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_56.hex_2d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FourierJacobiAverage
import Definitions.hex_0e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinPartIdemMulMemIff
import Definitions.hex_95.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalBasic
import Definitions.hex_75.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableOfMemSB
import Definitions.hex_b1.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExDownExUpAndExUpExDown
import Definitions.hex_ba.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticValTauCompat
import Definitions.hex_d5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StandardAdelicCharacterLocalComponentNeOne
import Definitions.hex_13.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_MemLevelFunOfIsAutFun
import Definitions.hex_e6.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsHermitianAuxiliaryVectorSystemBesselVectors
import Definitions.hex_f0.hex_05.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PositionOneOfUnique
import Theorems.hex_33.hex_a6.Thm_GlobalTheory_LocFrame_vec_ne_zero
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_96.hex_ea.Thm_Formalism_L2_Pj_cmHost_imaginaryGenerator_ne_zero
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_Grow_IsQuotIntL1_zero
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_Grow_RapidDec_zero
import Theorems.hex_0b.hex_ee.Thm_GlobalTheory_LocFrame_IsBesFrame_exists_scale
import Theorems.hex_e4.hex_78.Thm_GlobalTheory_LocFrame_IsFJFrameT_exists_scale
import Theorems.hex_75.hex_af.Thm_UpperTheory_MUQ_even
import Theorems.hex_28.hex_be.Thm_UpperTheory_MU_even
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.SplitWeil
open GlobalTheory.AdelicU (splitProj compFin splitEquiv splitEquivIn splitHom isCMExt_host)
open GlobalTheory.EmbChart (tensAt atPlace idem)
open GlobalTheory.StepData (LatFrame reGL)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocFrame
variable {D : D7} {v : HeightOneSpectrum (𝓞 D.host.F)}
variable {Y X : ℕ → HSp D} {s : ℕ} (C : ChainDec Y X s)
variable (ψ : AddChar (AF D.host.F) ℂ) (hψ : ∀ x, ‖ψ x‖ = 1) (τ : D.host.E →ₐ[D.host.F] Fv D.host.F v)
  {n : ℕ → Type} [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
  (γ : ∀ j, LatFrame (Fv D.host.F v) (n j) (Fin (X j).rank))
variable {C ψ hψ τ γ} {β : ∀ j c, j + c = 2 * s + 1 → LatFrame (Fv D.host.F v) (n j ⊕ Fin c) (Fin (Y j).rank)}
namespace GlobalTheory.LocFrame
namespace IsRule
theorem _root_.solution (H : IsRule C ψ hψ τ γ β) (h1 : weilChar ψ hψ τ ≠ 1) (i ρ : ℕ) (h : i + ρ = s) :
    IsScaled _ _ τ ((C.dE i ρ h).i₀ * (C.oE i (Nat.le.intro h)).iA) (besselAuxiliaryVectors (C.dE i ρ h) (C.z₀ i ρ h)) (γ (2 * i))
      (β (2 * i) (2 * ρ + 1) (by omega))
      (normScale (τ D.host.xi0) (fun l => τ (coef (ρ + 1) (-hQ (C.L i) (C.ζ i) (C.ζ i)) l)) (τ D.host.xi0 ^ ρ)) := by
  have hx : τ D.host.xi0 ≠ 0 := (map_ne_zero τ).2 cmHost_imaginaryGenerator_ne_zero
  induction i generalizing ρ with
  | zero =>
    obtain rfl : ρ = s := by omega
    obtain ⟨t₀, ht⟩ := (H.even 0 ρ h).exists_scale hψ _ _ h1 (C.line 0 ρ.zero_le)
    have h2 := ht.2 ⟨ρ, by omega⟩
    have h3 := vec_ne_zero (β (2 * 0) (2 * ρ + 1) (by omega)) (.inr ⟨ρ, by omega⟩)
    rw [normScale_coef τ _ _ _ ρ.lt_succ_self, besselAuxiliaryVectors, if_neg (lt_irrefl _), if_pos rfl, H.start] at h2
    rw [H.start] at h3
    obtain rfl : t₀ = τ D.host.xi0 ^ ρ := (div_eq_one_iff_eq (pow_ne_zero _ hx)).1
      (smul_left_injective _ h3 (h2.symm.trans (one_smul _ _).symm))
    exact ht
  | succ i ih =>
    have h' : i + (ρ + 1) = s := by omega
    obtain ⟨t₀, ht⟩ := (H.even (i + 1) ρ h).exists_scale hψ _ _ h1 (C.line _ (by omega))
    have h2 := H.stepOdd i _ h' (by omega) (by omega)
    have h3 := H.stepEven i _ h' (by omega) (by omega)
    have h4 := vec_ne_zero (β (2 * (i + 1)) (2 * ρ + 1) (by omega)) (.inr ⟨0, by omega⟩)
    rw [(ih _ h').2, normScale_coef τ _ _ _ (Nat.succ_pos _), xZeroQ_first τ _ _ _ ρ.succ_pos] at h2
    rw [h2, pow_zero, div_one, pow_succ, xLastQ_first, ht.2, normScale_coef τ _ _ _ ρ.succ_pos, pow_zero, div_one] at h3
    rw [ht.2] at h4
    obtain rfl : t₀ = τ D.host.xi0 ^ ρ := smul_left_injective _ (right_ne_zero_of_smul h4) h3
    exact ht
end IsRule
end GlobalTheory.LocFrame
