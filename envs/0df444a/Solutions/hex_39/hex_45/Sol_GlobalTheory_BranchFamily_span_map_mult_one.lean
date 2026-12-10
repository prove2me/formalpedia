-- Prove2me | solution 1 for GlobalTheory.BranchFamily.span_map_mult_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T14:18:38.336673+00:00
-- url     : https://prove2.me/submissions/6e9b9d0a-0239-4b2c-a162-ff14e57e0adc

import Mathlib
import Definitions.hex_43.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EvalAtOneExtremalMul
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_cb.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TopFormula
import Definitions.hex_2e.hex_36.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_BrEqv
import Definitions.hex_f7.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EqSmulOfUnitaryEquivariant
import Definitions.hex_2c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemSpanTprodOfCommuteAtEachPlace
import Definitions.hex_6b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsPiTensorMvPolynomialEquivBlocks
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e0.hex_49.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingNormalisedOfAdjoint
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BranchingMultiplicityOneUnitaryFamilies
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_a3.hex_2e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_mp
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_33.hex_3e.Thm_Formalism_G_LogP_hb0
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.KJInf Formalism.L2.Ker
noncomputable section
open GlobalTheory GlobalTheory.BranchFamily
open MvPolynomial
variable {ι : Type} [Fintype ι]
namespace GlobalTheory.BranchFamily
theorem _root_.solution {V W : ι → Type} [∀ τ, AddCommGroup (V τ)] [∀ τ, Module ℂ (V τ)]
    [∀ τ, AddCommGroup (W τ)] [∀ τ, Module ℂ (W τ)] (C : ∀ τ, Set (V τ →ₗ[ℂ] W τ))
    (hC : ∀ τ, ∀ t ∈ C τ, ∀ t₀ ∈ C τ, t₀ ≠ 0 → ∃ c : ℂ, t = c • t₀)
    (Q Q₀ : PiTensorProduct ℂ V →ₗ[ℂ] PiTensorProduct ℂ W)
    (hQ : Q ∈ Submodule.span ℂ {T | ∃ t : ∀ τ, V τ →ₗ[ℂ] W τ, (∀ τ, t τ ∈ C τ) ∧ T = PiTensorProduct.map t})
    (hQ₀ : Q₀ ∈ Submodule.span ℂ {T | ∃ t : ∀ τ, V τ →ₗ[ℂ] W τ, (∀ τ, t τ ∈ C τ) ∧ T = PiTensorProduct.map t})
    (h0 : Q₀ ≠ 0) : ∃ c : ℂ, Q = c • Q₀ := by
  by_cases hex : ∀ τ, ∃ t ∈ C τ, t ≠ 0
  · choose t0 ht0 hne using hex
    have hle : Submodule.span ℂ {T | ∃ t : ∀ τ, V τ →ₗ[ℂ] W τ, (∀ τ, t τ ∈ C τ) ∧ T = PiTensorProduct.map t} ≤
        ℂ ∙ PiTensorProduct.map t0 := by
      rw [Submodule.span_le]
      rintro _ ⟨t, ht, rfl⟩
      choose c hc using fun τ => hC τ (t τ) (ht τ) (t0 τ) (ht0 τ) (hne τ)
      have : t = fun τ => c τ • t0 τ := funext hc
      have h2 : PiTensorProduct.map t = (∏ τ, c τ) • PiTensorProduct.map t0 := by
        rw [this]
        exact (PiTensorProduct.mapMultilinear ℂ V W).map_smul_univ c t0
      rw [h2]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hle hQ)
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp (hle hQ₀)
    have hb0 : b ≠ 0 := by
      rintro rfl
      exact h0 (by rw [← hb, zero_smul])
    refine ⟨a / b, ?_⟩
    rw [← ha, ← hb, smul_smul, div_mul_cancel₀ _ hb0]
  · push_neg at hex
    obtain ⟨τ, hτ⟩ := hex
    have hle : Submodule.span ℂ {T | ∃ t : ∀ τ, V τ →ₗ[ℂ] W τ, (∀ τ, t τ ∈ C τ) ∧ T = PiTensorProduct.map t} ≤ ⊥ := by
      rw [Submodule.span_le]
      rintro _ ⟨t, ht, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_bot, ← PiTensorProduct.mapMultilinear_apply]
      exact MultilinearMap.map_coord_zero _ τ (hτ _ (ht τ))
    exact absurd ((Submodule.mem_bot ℂ).mp (hle hQ₀)) h0
end GlobalTheory.BranchFamily
