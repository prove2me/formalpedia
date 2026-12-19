-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZShell.SwapPair.product_two_contragredient_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T09:42:49.440969+00:00
-- url     : https://prove2.me/submissions/6dd64d1c-976d-43c5-a227-6df3b12d5ef4

import Mathlib
import Definitions.hex_8f.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMulVec
import Definitions.hex_44.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnlinkedCommuteOfIrreducible
import Definitions.hex_a7.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HighestDerivativeOfProduct
import Definitions.hex_64.hex_a9.Def_BuildAid_D3
import Definitions.hex_e8.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvariantPairingSegmentProduct
import Theorems.hex_bc.hex_a9.Thm_P2M_GlobalTheory_CompanionTheory_BZShell_SwapPair_contra_ind__swap_e6012199671b
import Theorems.hex_32.hex_af.Thm_P2M_GlobalTheory_CompanionTheory_BZShell_SwapPair_ind__contra_equiv_01cb07458a67
import Theorems.hex_08.hex_9b.Thm_P2M_GlobalTheory_CompanionTheory_BZShell_SwapPair_isIrreducible_ind__segTerm_4b8fecd80bcf
import Theorems.hex_03.hex_a1.Thm_GlobalTheory_CompanionTheory_BZShell_SwapPair_segTerm_zero
import Theorems.hex_fb.hex_3b.Thm_GlobalTheory_CompanionTheory_BZShell_SwapPair_segTerm_one
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_96.hex_c9.Thm_Formalism_L2_NG_AlgWt_Iso_refl
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_75.hex_82.Thm_Formalism_L2_NG_IsoRep_refl
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_65.hex_48.Thm_GlobalTheory_AutMult_IsIsotypicAlg_refl
import Theorems.hex_53.hex_2d.Thm_GlobalTheory_CompanionTheory_BZCuspPair_irrAdm
import Theorems.hex_57.hex_06.Thm_GlobalTheory_CompanionTheory_HighestDeriv_nonempty_prod2_equiv
import Theorems.hex_ca.hex_fc.Thm_GlobalTheory_CompanionTheory_ZcDual_nonempty_equiv_contra_twist
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_54.hex_6c.Thm_GlobalTheory_CuspMult_IsFinIso_refl
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_d5.hex_4c.Thm_GlobalTheory_GLp_Supp_InInd_irr
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_13.hex_26.Thm_GlobalTheory_LocLanglands_PlaceIso_refl
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LocalQuad_HermClass_Congr_refl
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_fd.hex_80.Thm_GlobalTheory_LocalThetaGL_isIrreducible_twist
import Theorems.hex_7e.hex_6b.Thm_GlobalTheory_LvT_Shared_refl
import Theorems.hex_27.hex_05.Thm_GlobalTheory_Phase_GaussSum_twist
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_a8.hex_08.Thm_GlobalTheory_RealWeil_IsHeis_twist
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_4d.hex_4f.Thm_GlobalTheory_SmGL_absPow_neg
import Theorems.hex_64.hex_05.Thm_GlobalTheory_SmGL_isSmooth_twist
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_Automorphic_IsSubquotient_trans
import Theorems.hex_84.hex_48.Thm_GroundTheory_Automorphic_Parabolic_Refines_refl
import Theorems.hex_29.hex_8a.Thm_GroundTheory_Automorphic_Parabolic_Refines_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil GlobalTheory.JHMult GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.CompanionTheory.BZSegComm GlobalTheory.CompanionTheory.BZShell
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZShell GlobalTheory.CompanionTheory.BZShell.SwapPair
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.CompanionTheory.BZShell.SwapPair
theorem _root_.solution {a : ℕ} (σ : IrrRep (GL (Fin a) k))
    (hirr : (multiProd (GlobalTheory.Published.consecBlocks 2 a) (segTerm σ.ρ 2)).IsIrreducible) :
    Nonempty ((prod2 (k := k) rfl (contra σ.ρ) (twist (contra σ.ρ) (dpow a (-1)))).Equiv
      (contra (prod2 (k := k) rfl (twist σ.ρ (dpow a 1)) σ.ρ))) := by
  have hA := GlobalTheory.CompanionTheory.BZCuspPair.irrAdm
  have hs := σ.smooth
  have hi := σ.irr
  have hs₁ : IsSmooth (twist σ.ρ (dpow (k := k) a 1)) := isSmooth_twist hs (isSmoothChar_absPow _).detChar
  have hi₁ : (twist σ.ρ (dpow (k := k) a 1)).IsIrreducible := isIrreducible_twist hi _
  have hX : (ind₂ (stdSum (rfl : a + a = a + a)) (extTensor σ.ρ (twist σ.ρ (dpow (k := k) a 1)))).IsIrreducible := by
    have h := isIrreducible_ind₂_segTerm σ.ρ (by omega : 2 * a = a + a) rfl hirr
    rwa [segTerm_zero, segTerm_one] at h
  have S := contra_ind₂_swap σ.ρ (twist σ.ρ (dpow (k := k) a 1)) hs hi hs₁ hi₁ rfl rfl hX
  have B₁ := ind₂_contra_equiv σ.ρ (twist σ.ρ (dpow (k := k) a 1)) hs hi hs₁ hi₁ rfl
  have B₂ := ind₂_contra_equiv (twist σ.ρ (dpow (k := k) a 1)) σ.ρ hs₁ hi₁ hs hi rfl
  have Tw : Nonempty ((twist (contra σ.ρ) (dpow (k := k) a (-1))).Equiv (contra (twist σ.ρ (dpow (k := k) a 1)))) :=
    GlobalTheory.CompanionTheory.ZcDual.nonempty_equiv_contra_twist hA σ.ρ hs hi (isSmoothChar_absPow _) (isSmoothChar_absPow _)
      (by rw [Complex.ofReal_neg, absPow_neg, mul_inv_cancel])
  have P₁ := GlobalTheory.CompanionTheory.HighestDeriv.nonempty_prod2_equiv (k := k) (contra σ.ρ) (twist (contra σ.ρ) (dpow (k := k) a (-1)))
  have P₂ := GlobalTheory.CompanionTheory.HighestDeriv.nonempty_prod2_equiv (k := k) (twist σ.ρ (dpow (k := k) a 1)) σ.ρ
  refine S.elim fun s => B₁.elim fun b₁ => B₂.elim fun b₂ => Tw.elim fun τ => P₁.elim fun p₁ => P₂.elim fun p₂ => ?_
  have c₁ : (prod2 (k := k) rfl (contra σ.ρ) (twist (contra σ.ρ) (dpow a (-1)))).Equiv
      (ind₂ (stdSum (rfl : a + a = a + a)) (extTensor (contra σ.ρ) (contra (twist σ.ρ (dpow (k := k) a 1))))) :=
    p₁.trans (ind₂Equiv _ (extTensorCongr (.refl _) τ))
  have c₂ : (contra (ind₂ (stdSum (rfl : a + a = a + a)) (extTensor (twist σ.ρ (dpow (k := k) a 1)) σ.ρ))).Equiv
      (contra (prod2 (k := k) rfl (twist σ.ρ (dpow a 1)) σ.ρ)) :=
    GlobalTheory.ContraRefl.contraEquiv p₂
  exact ⟨c₁.trans (b₁.trans (s.trans (b₂.trans c₂)))⟩
end GlobalTheory.CompanionTheory.BZShell.SwapPair
