-- Prove2me | solution 1 for GlobalTheory.ConeSmall.eis_rat_left_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:00:54.818698+00:00
-- url     : https://prove2.me/submissions/ce346fbf-a09f-4c60-acce-78d8706449c2

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_4a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConeRepresentatives
import Definitions.hex_9c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinSeriesRationalInvariant
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_7f.hex_fb.Thm_Formalism_IndefR_FWT_RhoIs_unique
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_77.hex_b2.Thm_GlobalTheory_CMVal_ExpAt_unique
import Theorems.hex_c8.hex_b5.Thm_GlobalTheory_CMVal_IsHeckeL_unique
import Theorems.hex_bf.hex_2a.Thm_GlobalTheory_CMVal_IsLatSum_unique
import Theorems.hex_f3.hex_1c.Thm_GlobalTheory_CMVal_IsToricSum_unique
import Theorems.hex_4e.hex_f3.Thm_GlobalTheory_ConeSmallCT_exists_isReps
import Theorems.hex_31.hex_0c.Thm_GlobalTheory_Cont_CoeffAt_unique
import Theorems.hex_d9.hex_30.Thm_GlobalTheory_Cont_HolValueAt_unique
import Theorems.hex_16.hex_d7.Thm_GlobalTheory_Cont_ValueAt_unique
import Theorems.hex_2b.hex_e4.Thm_GlobalTheory_CuspRep_CG_HasSat_unique
import Theorems.hex_42.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_unique
import Theorems.hex_82.hex_92.Thm_GlobalTheory_CuspRep_CuspidalL2GL_IsFinitePartOf_unique
import Theorems.hex_45.hex_7c.Thm_GlobalTheory_Dec_IsFdegG_unique
import Theorems.hex_cf.hex_0b.Thm_GlobalTheory_Dec_IsOpOf_unique
import Theorems.hex_3d.hex_38.Thm_GlobalTheory_Eis_EisCoeffAt_unique
import Theorems.hex_1e.hex_9b.Thm_GlobalTheory_Eis_EisValueAt_unique
import Theorems.hex_5e.hex_d4.Thm_GlobalTheory_Eis_ZetaCoeffAt_unique
import Theorems.hex_65.hex_b6.Thm_GlobalTheory_Eis_ZetaValueAt_unique
import Theorems.hex_d2.hex_90.Thm_GlobalTheory_Grow_IsQuotIntL1_unique
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_b9.hex_18.Thm_GlobalTheory_HeckeGal_IsLAdicOf_unique
import Theorems.hex_49.hex_e7.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CompletedLStripBounds_IsCompletedL_unique
import Theorems.hex_a3.hex_2c.Thm_GlobalTheory_LFun_HasSatGL_unique
import Theorems.hex_f6.hex_57.Thm_GlobalTheory_LFun_IsCont_unique
import Theorems.hex_25.hex_08.Thm_GlobalTheory_LFun_IsSatVecGL_unique
import Theorems.hex_a1.hex_9e.Thm_GlobalTheory_LGrp_HasGJValue_unique
import Theorems.hex_d3.hex_30.Thm_GlobalTheory_LGrp_HasGJ_unique
import Theorems.hex_52.hex_17.Thm_GlobalTheory_LocGL_IsCosocle_unique
import Theorems.hex_1d.hex_75.Thm_GlobalTheory_LocGL_IsLSeg_unique
import Theorems.hex_0c.hex_4f.Thm_GlobalTheory_LocGL_IsSocle_unique
import Theorems.hex_ac.hex_e8.Thm_GlobalTheory_LocGL_IsZSeg_unique
import Theorems.hex_fe.hex_08.Thm_GlobalTheory_Orb_IsCharFn_unique
import Theorems.hex_9f.hex_4b.Thm_GlobalTheory_Orb_IsGroupCoord_inv_mem
import Theorems.hex_8b.hex_6c.Thm_GlobalTheory_Orb_IsQuotMeasure_unique
import Theorems.hex_14.hex_32.Thm_GlobalTheory_Published_FlathFactorisation_unique
import Theorems.hex_4f.hex_e3.Thm_GlobalTheory_Published_IsArtinMap_unique
import Theorems.hex_da.hex_be.Thm_GlobalTheory_Published_IsHilbertClassField_unique
import Theorems.hex_1a.hex_31.Thm_GlobalTheory_RealInd_IsIndModel_unique
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_RestrMeas_IsHaarProd_unique
import Theorems.hex_89.hex_e6.Thm_GlobalTheory_ToricDenom_IsClassTerm_unique
import Theorems.hex_4e.hex_57.Thm_GlobalTheory_WeilM_IsTilde_unique
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.ConeSmall
namespace GlobalTheory.ConeSmall
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {σ : E →ₐ[F] E} {n : ℕ}
    {J : Matrix (Fin n) (Fin n) E} (K : Subgroup (UA σ J)) (x : Fin n → E) (Eis : ℂ → UA σ J → ℂ),
    GlobalTheory.ConeSmall.IsEisSer K x Eis → ∀ s : ℂ, ((n : ℝ) - 1) / 2 < s.re → ∀ γ ∈ ratU σ J, ∀ g, Eis s (γ * g) = Eis s g := by
  intro F E _ _ _ _ _ σ n J K x Eis hE s hs γ₀ hγ₀ g
  obtain ⟨hf, -, -, hsum⟩ := hE
  obtain ⟨T, hTsub, hT⟩ := GlobalTheory.ConeSmallCT.exists_isReps F E σ n J x
  let T' : Set (UA σ J) := (· * γ₀) '' T
  have hT'sub : T' ⊆ ratU σ J := by
    rintro _ ⟨t, ht, rfl⟩
    exact mul_mem (hTsub ht) hγ₀
  have hT' : ∀ γ ∈ ratU σ J, ∃! t, t ∈ T' ∧ ∃ l : (AE F E)ˣ,
      mat (γ * t⁻¹) *ᵥ incV F x = l.1 • incV F x := by
    intro γ hγ
    obtain ⟨t, ⟨htT, hl⟩, huniq⟩ := hT (γ * γ₀⁻¹) (mul_mem hγ (inv_mem hγ₀))
    refine ⟨t * γ₀, ⟨⟨t, htT, rfl⟩, ?_⟩, ?_⟩
    · have e1 : γ * (t * γ₀)⁻¹ = γ * γ₀⁻¹ * t⁻¹ := by group
      rw [e1]
      exact hl
    · rintro _ ⟨⟨u, huT, rfl⟩, hu⟩
      have e2 : γ * (u * γ₀)⁻¹ = γ * γ₀⁻¹ * u⁻¹ := by group
      rw [e2] at hu
      rw [huniq u ⟨huT, hu⟩]
  have h1 := hsum T hTsub hT s hs (γ₀ * g)
  have h2 := hsum T' hT'sub hT' s hs g
  let e : T ≃ T' := Equiv.Set.image (· * γ₀) T (mul_left_injective γ₀)
  have h3 : HasSum (fun t : T' => (hf (t.1 * g) : ℂ) ^ (s + ((n : ℂ) - 1) / 2)) (Eis s (γ₀ * g)) := by
    rw [← e.hasSum_iff]
    convert h1 using 3 with t
    show ((hf ((t.1 * γ₀) * g) : ℝ) : ℂ) ^ (s + ((n : ℂ) - 1) / 2) = _
    rw [mul_assoc]
  exact h3.unique h2
end GlobalTheory.ConeSmall
