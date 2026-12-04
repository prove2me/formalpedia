-- Prove2me | solution 1 for GlobalTheory.PureMatch.Transport.fFun_trM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T16:03:15.268438+00:00
-- url     : https://prove2.me/submissions/1bc85169-7d6d-4df5-9265-23e34744c0ab

import Mathlib
import Definitions.hex_9f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousComplEquivSymm
import Definitions.hex_9b.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaFunctionTransportLocalFieldIso
import Theorems.hex_17.hex_df.Thm_GlobalTheory_PureMatch_Transport_gdet_glTrEquiv_ffun
import Theorems.hex_36.hex_05.Thm_GlobalTheory_PureMatch_Transport_invT_glTrEquiv_ffun
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_83.hex_fe.Thm_GlobalTheory_FlipMatch_FieldTransport_apow_map
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_51.hex_17.Thm_GlobalTheory_FunObj_SquareTriple_of_forall
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_05.hex_89.Thm_GlobalTheory_Mass_IsFinProj_surjective
import Theorems.hex_a5.hex_25.Thm_GlobalTheory_PureMatch_Transport_map_pullMeas
import Theorems.hex_a2.hex_95.Thm_GlobalTheory_PureMatch_Transport_trM_mul
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_f2.hex_e9.Thm_GlobalTheory_SplitFlip_frameMatrixFirstColumnBlock_mul_apply
import Theorems.hex_67.hex_7d.Thm_GlobalTheory_SplitFlip_frameMatrixSecondColumnBlock_mul_apply
import Theorems.hex_94.hex_5e.Thm_GlobalTheory_SplitFlip_splitTheta_fFun_frameFirstBlock_mul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix
open scoped Pointwise
open GlobalTheory.SplitFlip GlobalTheory.FlipMatch GlobalTheory.FlipMatch.FieldTransport GlobalTheory.PureMatch.Transport
noncomputable section
open GlobalTheory GlobalTheory.PureMatch GlobalTheory.PureMatch.Transport
namespace GlobalTheory.PureMatch.Transport
theorem _root_.solution : ∀ {k k' : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [Field k'] [ValuativeRel k'] [TopologicalSpace k'] [IsNonarchimedeanLocalField k'] {j : k ≃+* k'} {A A' D A₂ A₂' D₂ : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype D] [DecidableEq D] [Fintype A₂] [DecidableEq A₂] [Fintype A₂'] [DecidableEq A₂'] [Fintype D₂] [DecidableEq D₂] [MeasurableSpace k] [BorelSpace k] [MeasurableSpace k'] [BorelSpace k'] (hj : IsLocIso j) (rA : A₂ ≃ A) (rA' : A₂' ≃ A') (cD : D₂ ≃ D) (μ₂ : Measure (GL A₂' k')) [μ₂.IsHaarMeasure] (σ₂ : A₂ ⊕ A₂' ≃ D₂) (σ : A ⊕ A' ≃ D), (∀ s, cD (σ₂ s) = σ (Sum.map rA rA' s)) → ∀ (ν₂ : k'ˣ →* ℂˣ) (ν : kˣ →* ℂˣ), (∀ x, ν x = ν₂ (Units.map (j : k →* k') x)) → ∀ (Ψ : Matrix A₂' D₂ k' → ℂ) (Z : Matrix A D k), fFun μ₂ σ₂ ν₂ Ψ (trM j rA cD Z) = fFun (pullMeas hj rA' μ₂) σ ν (fun Y => Ψ (trM j rA' cD Y)) Z := by
  intro k k' _ _ _ _ _ _ _ _ j A A' D A₂ A₂' D₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hj rA rA' cD μ₂ _ σ₂ σ hσ ν₂ ν hν Ψ Z
  have hcard : Fintype.card D₂ = Fintype.card D := Fintype.card_congr cD
  have hX : ∀ M : Matrix D D k, trM j rA cD (X0 k σ * M) = X0 k' σ₂ * trM j cD cD M := fun M => by
    ext r c
    rw [trM_apply, frameMatrixFirstColumnBlock_mul_apply, frameMatrixFirstColumnBlock_mul_apply, trM_apply, hσ]; rfl
  have hY : ∀ M : Matrix D D k, trM j rA' cD (Y0 k σ * M) = Y0 k' σ₂ * trM j cD cD M := fun M => by
    ext r c
    rw [trM_apply, frameMatrixSecondColumnBlock_mul_apply, frameMatrixSecondColumnBlock_mul_apply, trM_apply, hσ]; rfl
  have hS : ∀ Y : Matrix A' D k, smallF μ₂ ν₂ Ψ (trM j rA' cD Y) =
      smallF (pullMeas hj rA' μ₂) ν (fun Y => Ψ (trM j rA' cD Y)) Y := fun Y => by
    conv_lhs => rw [← map_pullMeas hj rA' μ₂]
    unfold smallF
    have := integral_map_equiv (μ := pullMeas hj rA' μ₂) (glTr hj rA').toHomeomorph.toMeasurableEquiv
      (fun g => Ψ (g.val * trM j rA' cD Y) * (ν₂ (gdet g) : ℂ) * apow (gdet g) ((Fintype.card D₂ : ℂ) / 2))
    refine Eq.trans this ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    show Ψ ((glTrEquiv j rA' g).val * trM j rA' cD Y) * ν₂ (gdet (glTrEquiv j rA' g)) *
      apow (gdet (glTrEquiv j rA' g)) _ = _
    rw [gdet_glTrEquiv_ffun, apow_map hj, ← hν, glTrEquiv_val, ← trM_mul, hcard]
  by_cases h : ∃ h : GL D k, Z = X0 k σ * (invT h).val
  · obtain ⟨h, rfl⟩ := h
    rw [hX, ← invT_glTrEquiv_ffun, splitTheta_fFun_frameFirstBlock_mul, splitTheta_fFun_frameFirstBlock_mul, gdet_glTrEquiv_ffun, apow_map hj, ← hν,
      glTrEquiv_val, ← hY, hS, hcard]
  · have h' : ¬ ∃ h₂ : GL D₂ k', trM j rA cD Z = X0 k' σ₂ * (invT h₂).val := by
      rintro ⟨h₂, H⟩
      obtain ⟨g, rfl⟩ := (glTrEquiv j cD).surjective h₂
      rw [invT_glTrEquiv_ffun, ← hX] at H
      exact h ⟨g, trM_injective j rA cD H⟩
    rw [fFun, fFun, dif_neg h, dif_neg h']
end GlobalTheory.PureMatch.Transport
