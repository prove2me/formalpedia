-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.StabForm.rank_le_of_pairing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:00:16.83777+00:00
-- url     : https://prove2.me/submissions/3c8ae742-3bf0-4b6e-af8a-b1759eb846d1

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
import Theorems.hex_09.hex_52.Thm_GlobalTheory_CompanionTheory_StabForm_pair_iter
import Theorems.hex_70.hex_ba.Thm_GlobalTheory_CompanionTheory_StabForm_iterPhi_zero_equiv
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_bb.hex_52.Thm_GlobalTheory_CompanionTheory_BZCuspPair_detChar_zero
import Theorems.hex_c7.hex_61.Thm_GlobalTheory_CompanionTheory_BZCuspPair_pair_iter
import Theorems.hex_f6.hex_ca.Thm_GlobalTheory_CompanionTheory_TwistedDual_rank_le_one_iff_rank_dual_le_one
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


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
theorem _root_.solution (ψ : AddChar k Circle) (hc : Continuous ψ) (h1 : ψ ≠ 1) (m : ℕ) (τ τ' : MRep k m)
    (hs : IsSmooth τ.ρ) (hs' : IsSmooth τ'.ρ) (B : τ.V →ₗ[ℂ] τ'.V →ₗ[ℂ] ℂ)
    (hB : ∀ (p : Mir k m) v v', B (τ.ρ p v) (τ'.ρ p v') = B v v')
    (hn : ∀ v, v ≠ 0 → ∃ v', B v v' ≠ 0)
    (hr : Module.rank ℂ (τ'.V ⧸ twKer τ'.ρ (derUnipM k m 0) (derCharM k ψ⁻¹ m 0)) ≤ 1) :
    Module.rank ℂ (τ.V ⧸ twKer τ.ρ (derUnipM k m 0) (derCharM k ψ m 0)) ≤ 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 0 + j := ⟨m, (Nat.zero_add m).symm⟩
  obtain ⟨B', hB'⟩ := pair_iter ψ hc h1 j 0 τ τ' hs hs' B (fun p v v' => by
    rw [GlobalTheory.CompanionTheory.BZCuspPair.detChar_zero, one_mul]
    exact hB p v v') hn
  obtain ⟨e⟩ := iterPhi_zero_equiv ψ j τ
  obtain ⟨e'⟩ := iterPhi_zero_equiv ψ⁻¹ j τ'
  rw [e.rank_eq]
  rw [e'.rank_eq] at hr
  have hd := (GlobalTheory.CompanionTheory.TwistedDual.rank_le_one_iff_rank_dual_le_one _).1 hr
  refine le_trans (LinearMap.rank_le_of_injective B' ?_) hd
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  by_contra h0
  obtain ⟨w', h⟩ := hB' w h0
  exact h (by rw [hw]; rfl)
end GlobalTheory.CompanionTheory.StabForm
