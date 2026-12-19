-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.StabForm.form_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T01:11:25.943331+00:00
-- url     : https://prove2.me/submissions/73a23a88-8e95-49bb-bade-6c25de705f8f

import Mathlib
import Definitions.hex_8f.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMulVec
import Definitions.hex_9e.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenKerDerChar
import Definitions.hex_89.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFiniteSupport
import Definitions.hex_bc.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNontrivialDerivativeStatement
import Definitions.hex_88.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalTwistedKernelTopStatement
import Definitions.hex_76.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeZeroWhittakerKernelStatement
import Definitions.hex_c6.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictionMirabolicTwistedKernelStatement
import Definitions.hex_77.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalIsGeneric
import Definitions.hex_b9.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothIterPhi
import Definitions.hex_9f.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerCharEqOneOfMemUnipRad
import Definitions.hex_85.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairIterPhiMir
import Definitions.hex_97.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvariantPairingMirabolicSmooth
import Definitions.hex_fe.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativePreservesSubquotient
import Definitions.hex_db.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EquivariantFunctionalsEqDualAnnihilator
import Definitions.hex_df.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FixedEqFixedVectors
import Definitions.hex_4e.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipBEqUnipotent
import Definitions.hex_61.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalInvTranspose
import Definitions.hex_42.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspProdCharTransport
import Definitions.hex_fe.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmoothContragredientIrreducibleAndReflexive
import Definitions.hex_ee.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLevelCharacterAtConjugateSplitPlace
import Definitions.hex_94.hex_3b.Def_GroundTheory_AutomorphicForms_ContragredientTranspose
import Definitions.hex_62.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumFilterSuperdiag
import Definitions.hex_32.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialTwJacquetOfSurjective
import Definitions.hex_ca.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalMirabolicInvariantPairingScalar
import Theorems.hex_d5.hex_9a.Thm_GlobalTheory_CompanionTheory_StabForm_rank_top_le_one
import Theorems.hex_80.hex_7a.Thm_GlobalTheory_CompanionTheory_StabForm_whit_line
import Theorems.hex_9b.hex_f3.Thm_GlobalTheory_CompanionTheory_StabForm_mir_irreducible
import Theorems.hex_12.hex_a3.Thm_GlobalTheory_CompanionTheory_StabForm_mir_scalar
import Theorems.hex_fd.hex_29.Thm_GlobalTheory_CompanionTheory_StabForm_form_dichotomy
import Theorems.hex_1e.hex_99.Thm_GlobalTheory_CompanionTheory_StabForm_rank_le_of_pairing
import Theorems.hex_dc.hex_10.Thm_GlobalTheory_CompanionTheory_StabForm_isSmooth_sumRep
import Theorems.hex_a8.hex_1a.Thm_GlobalTheory_CompanionTheory_StabForm_not_rank_sum_le_one
import Theorems.hex_ca.hex_90.Thm_GlobalTheory_CompanionTheory_StabForm_invTranspose_mulVec
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_38.hex_0e.Thm_GlobalTheory_AdelicU_IsSplitBasis_dual
import Theorems.hex_53.hex_2d.Thm_GlobalTheory_CompanionTheory_BZCuspPair_irrAdm
import Theorems.hex_58.hex_40.Thm_GlobalTheory_CompanionTheory_BZCuspPair_isSmooth_resM
import Theorems.hex_b4.hex_be.Thm_GlobalTheory_CompanionTheory_BZDeriv_isSmooth_resM
import Theorems.hex_cb.hex_79.Thm_GlobalTheory_CompanionTheory_BZMirSub_isSmooth_resM
import Theorems.hex_02.hex_72.Thm_GlobalTheory_ContraRefl_contra_isIrreducible
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_f4.hex_ad.Thm_GlobalTheory_FinGL_Transport_isIrreducible_comp
import Theorems.hex_d5.hex_4c.Thm_GlobalTheory_GLp_Supp_InInd_irr
import Theorems.hex_40.hex_b2.Thm_GlobalTheory_InvTransposeCusp_isCuspidal_comp_invTranspose
import Theorems.hex_e1.hex_d2.Thm_GlobalTheory_LocGL_exists_continuous_addChar_ne_one
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_dd.hex_8d.Thm_GlobalTheory_SmGL_isSmooth_comp
import Theorems.hex_1d.hex_1c.Thm_GlobalTheory_SmGL_isSmooth_contra
import Theorems.hex_37.hex_92.Thm_GlobalTheory_SqIntUnit_compactOpen_basis
import Theorems.hex_b4.hex_e6.Thm_GlobalTheory_ThetaLiftGL_compactOpen_basis
import Theorems.hex_1a.hex_a7.Thm_GlobalTheory_TypeTame_continuous_invTranspose
import Theorems.hex_3e.hex_6d.Thm_GlobalTheory_TypeTame_invTranspose_invTranspose
import Theorems.hex_26.hex_84.Thm_GroundTheory_Automorphic_ContragredientTranspose_isIrreducible_comp
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibOrd GlobalTheory.SplitWeil GlobalTheory.JHMult GlobalTheory.CompanionTheory.BZShell GlobalTheory.CompanionTheory.MirPair
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.StabForm
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.StabForm
theorem _root_.solution {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (m : ℕ) (σ : IrrRep (GL (Fin (m + 1)) k)) (hc : IsCuspidal σ.ρ)
    (β : σ.V →ₗ[ℂ] smoothPart σ.ρ.dual →ₗ[ℂ] ℂ)
    (hβ : ∀ g : GL (Fin (m + 1)) k,
      (g : Matrix (Fin (m + 1)) (Fin (m + 1)) k).mulVec (Pi.single (Fin.last m) 1) = Pi.single (Fin.last m) 1 →
      ∀ a l, β (σ.ρ g a) (contra σ.ρ g l) = β a l) :
    ∃ c : ℂ, ∀ a l, β a l = c * (l : Module.Dual ℂ σ.V) a := by
  obtain ⟨ψ, hψ, h1⟩ := GlobalTheory.LocGL.exists_continuous_addChar_ne_one k
  have hψi : Continuous (⇑(ψ⁻¹ : AddChar k Circle)) := by
    have e : (⇑ψ⁻¹ : k → Circle) = fun x => ψ (-x) := funext fun x => AddChar.inv_apply ψ x
    rw [e]
    exact hψ.comp continuous_neg
  have hG := GlobalTheory.SqIntUnit.compactOpen_basis k (m + 1)
  have hsurj : Function.Surjective (GlobalTheory.TypeTame.invTranspose (R := k) (m + 1)) := fun g =>
    ⟨_, GlobalTheory.TypeTame.invTranspose_invTranspose (m + 1) g⟩
  have hcont := GlobalTheory.TypeTame.continuous_invTranspose (R := k) (m + 1)
  have hadm : IsAdmissible σ.ρ := GlobalTheory.CompanionTheory.BZCuspPair.irrAdm k (m + 1) _ σ.ρ σ.smooth σ.irr
  have hci : (contra σ.ρ).IsIrreducible := GlobalTheory.ContraRefl.contra_isIrreducible hG hadm σ.irr
  let A : Representation ℂ (GL (Fin (m + 1)) k) σ.V := σ.ρ.comp (GlobalTheory.TypeTame.invTranspose (m + 1))
  let Y : Representation ℂ (GL (Fin (m + 1)) k) (smoothPart σ.ρ.dual) := (contra σ.ρ).comp (GlobalTheory.TypeTame.invTranspose (m + 1))
  have hAc : IsCuspidal A := GlobalTheory.InvTransposeCusp.isCuspidal_comp_invTranspose k (m + 1) _ σ.ρ hc
  have hAi : A.IsIrreducible := GlobalTheory.FinGL.Transport.isIrreducible_comp σ.ρ _ hsurj σ.irr
  have hYi : Y.IsIrreducible := GlobalTheory.FinGL.Transport.isIrreducible_comp (contra σ.ρ) _ hsurj hci
  have hYs : IsSmooth Y := isSmooth_comp (isSmooth_contra σ.ρ) _ hcont
  let P : σ.V →ₗ[ℂ] smoothPart σ.ρ.dual →ₗ[ℂ] ℂ := (smoothPart σ.ρ.dual).subtype.flip
  have hPev : ∀ g a l, P (σ.ρ g a) (contra σ.ρ g l) = P a l := by
    intro g a l
    show (l : Module.Dual ℂ σ.V) (σ.ρ g⁻¹ (σ.ρ g a)) = (l : Module.Dual ℂ σ.V) a
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have hnd : ∀ x, x ≠ 0 → ∃ y, P x y ≠ 0 := fun x hx => GlobalTheory.ContraRefl.exists_smooth_form_ne σ.smooth hG hx
  have hβ' : ∀ (p : Mir k m) a l, β (mres A p a) (mres Y p l) = β a l := fun p a l =>
    hβ _ (invTranspose_mulVec m p) a l
  have hP' : ∀ (p : Mir k m) a l, P (mres A p a) (mres Y p l) = P a l := fun p a l => hPev _ a l
  rcases form_dichotomy (mres A) (mres Y) β P hβ' hP' hnd (mir_irreducible m A hAc hAi)
    (fun φ hφ => mir_scalar m A hAc hAi φ hφ) with h | h
  · exact h
  · exfalso
    have hT := GlobalTheory.CompanionTheory.BZCuspPair.isSmooth_resM hAc.1
    have hY' := GlobalTheory.CompanionTheory.BZCuspPair.isSmooth_resM hYs
    have hr := rank_le_of_pairing ψ hψ h1 m ⟨σ.V × σ.V, sumRep (mres A)⟩ (resM k Y)
      (isSmooth_sumRep _ hT) hY' (LinearMap.coprod β P)
      (fun p v v' => by
        exact congrArg₂ (· + ·) (hβ' p v.1 v') (hP' p v.2 v'))
      (fun v hv => h v hv)
      (rank_top_le_one ψ⁻¹ hψi (inv_ne_one.2 h1) m Y hYs hYi)
    exact not_rank_sum_le_one (mres A) _ _ (whit_line ψ hψ h1 m A hAc hAi).1 hr
end GlobalTheory.CompanionTheory.StabForm
