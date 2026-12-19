-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.StabForm.mir_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T01:01:49.710737+00:00
-- url     : https://prove2.me/submissions/65b8f7ff-f27d-4beb-8599-4fb7e5b7e7a8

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
import Theorems.hex_80.hex_7a.Thm_GlobalTheory_CompanionTheory_StabForm_whit_line
import Theorems.hex_9b.hex_f3.Thm_GlobalTheory_CompanionTheory_StabForm_mir_irreducible
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e1.hex_d2.Thm_GlobalTheory_LocGL_exists_continuous_addChar_ne_one
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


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
theorem _root_.solution (m : ℕ) {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin (m + 1)) k) V)
    (hcu : IsCuspidal π) (hi : π.IsIrreducible) (φ : V →ₗ[ℂ] V)
    (hφ : ∀ (p : Mir k m) v, φ ((mres π) p v) = (mres π) p (φ v)) : ∃ c : ℂ, φ = c • LinearMap.id := by
  obtain ⟨ψ, hc, h1⟩ := GlobalTheory.LocGL.exists_continuous_addChar_ne_one k
  obtain ⟨hK, hline⟩ := whit_line ψ hc h1 m π hcu hi
  set K := twKer (mres π) (derUnipM k m 0) (derCharM k ψ m 0) with hKdef
  obtain ⟨x₀, hx₀⟩ := SetLike.exists_not_mem_of_ne_top K hK rfl
  obtain ⟨c, hcx⟩ := hline x₀ (φ x₀) hx₀
  refine ⟨c, ?_⟩
  have hφK : ∀ x ∈ K, φ x ∈ K := fun x hx =>
    twKer_le_comap_of (mres π) (mres π) _ _ φ hφ hx
  let D : V →ₗ[ℂ] V := φ - c • LinearMap.id
  have hDK : ∀ w, D w ∈ K := by
    intro w
    obtain ⟨a, ha⟩ := hline x₀ w hx₀
    have e : D w = a • D x₀ + D (w - a • x₀) := by
      rw [← map_smul, ← map_add]
      congr 1
      abel
    rw [e]
    refine K.add_mem (K.smul_mem a hcx) ?_
    exact K.sub_mem (hφK _ ha) (K.smul_mem c ha)
  have hst : ∀ (p : Mir k m), ∀ v ∈ LinearMap.range D, (mres π) p v ∈ LinearMap.range D := by
    rintro p _ ⟨w, rfl⟩
    refine ⟨(mres π) p w, ?_⟩
    show φ _ - c • _ = (mres π) p (φ w - c • w)
    rw [hφ, map_sub, map_smul]
    rfl
  rcases mir_irreducible m π hcu hi _ hst with h | h
  · have : D = 0 := LinearMap.range_eq_bot.1 h
    exact sub_eq_zero.1 this
  · exfalso
    apply hK
    rw [eq_top_iff]
    rintro x -
    have : x ∈ LinearMap.range D := by rw [h]; trivial
    obtain ⟨w, rfl⟩ := this
    exact hDK w
end GlobalTheory.CompanionTheory.StabForm
