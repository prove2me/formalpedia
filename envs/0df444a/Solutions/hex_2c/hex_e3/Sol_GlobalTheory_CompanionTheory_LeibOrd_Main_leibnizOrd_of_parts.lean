-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeibOrd.Main.leibnizOrd_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:37:24.719734+00:00
-- url     : https://prove2.me/submissions/5a7b9ec4-f3ea-4a1b-90d0-f4211d6bc52d

import Mathlib
import Definitions.hex_7a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsingletonOfGiso
import Definitions.hex_b3.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicExtensionExactStatement
import Definitions.hex_4a.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiPreservesIsomorphismStatement
import Definitions.hex_15.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PsiPreservesIsomorphismStatement
import Definitions.hex_a0.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiProductRankZeroTrivialStatement
import Definitions.hex_27.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiProductLeftRankZeroStatement
import Definitions.hex_b5.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictionProductRankZeroLeftStatement
import Definitions.hex_27.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictionProductRankZeroRightStatement
import Definitions.hex_e5.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeTwistedIsoStatement
import Definitions.hex_27.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistProductDistributesStatement
import Definitions.hex_a2.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistTwistAddStatement
import Definitions.hex_00.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFiltrationStatement
import Definitions.hex_39.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeibnizOrderOfExactSequences
import Theorems.hex_ea.hex_bd.Thm_GlobalTheory_CompanionTheory_LeibOrd_Main_derivB_iso
import Theorems.hex_62.hex_ec.Thm_GlobalTheory_CompanionTheory_LeibOrd_Main_chain_filtration
import Theorems.hex_a9.hex_e8.Thm_GlobalTheory_CompanionTheory_LeibOrd_Main_main_chain
import Theorems.hex_38.hex_2b.Thm_GlobalTheory_CompanionTheory_LeibOrd_Main_step_iso
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_9c.hex_8c.Thm_GlobalTheory_CompanionTheory_LeibOrd_Chain_iso
import Theorems.hex_4e.hex_92.Thm_GlobalTheory_CompanionTheory_LeibOrd_Chain_tw
import Theorems.hex_e1.hex_9e.Thm_GlobalTheory_CompanionTheory_LeibOrd_giso_symm
import Theorems.hex_c9.hex_f3.Thm_GlobalTheory_CompanionTheory_LeibOrd_giso_trans
import Theorems.hex_05.hex_a1.Thm_GlobalTheory_CompanionTheory_LeibOrd_giso_tw
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_da.hex_dd.Thm_GlobalTheory_FinWeil_IsHeis_iso
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_e2.hex_0e.Thm_GlobalTheory_LocGL_IsSpeh_tw
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_d3.hex_8f.Thm_GlobalTheory_Published_DiscreteSpectrumGL_iso
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_70.hex_48.Thm_GlobalTheory_WeilDeligne_IsFrobSS_iso
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeibOrd
open GlobalTheory.CompanionTheory.LeibOrd.Main
namespace GlobalTheory.CompanionTheory.LeibOrd.Main
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k],
    ResSeq k → PsiGP k → PhiGP k → PsiPG k → PhiPG k → PhiPG0 k → LeibnizOrd k := by
  intro k _ _ _ _ hRes hPsi hPhi hPsiPG hPhiPG hPhiPG0 ψ hc h1 r t ℓ n hn π₁ π₂ s₁ s₂
  have c0 := main_chain hRes hPsi hPhi hPsiPG hPhiPG hPhiPG0 ψ hc h1 ℓ r t n hn π₁ π₂ s₁ s₂
  have c1 := (c0.tw ((ℓ : ℝ) / 2)).iso (giso_symm (derivB_iso ψ ℓ ((π₁.prod π₂).cast hn)))
  obtain ⟨F, hF, htop, hbot, hstep⟩ := chain_filtration c1
  refine ⟨F, hF, htop, hbot, fun i hi => ?_⟩
  have hs := hstep i (Nat.zero_le _) (by omega)
  split_ifs with hcond
  · rcases hs with ⟨A', ⟨A, ⟨c, r', t', hac, h₁, h₂, hsz, hA⟩, hA'⟩, hq⟩ | ⟨hZ, _⟩
    · obtain rfl : c = ℓ - i := by omega
      obtain rfl : r' = r - i := by omega
      obtain rfl : t' = t - (ℓ - i) := by omega
      refine ⟨hsz, ?_⟩
      obtain ⟨q⟩ := hq
      obtain ⟨e⟩ := giso_trans hA' (giso_trans (giso_tw _ hA) (step_iso ψ hac (π₁.cast h₁) (π₂.cast h₂) hsz))
      exact ⟨q.trans e⟩
    · exact absurd hcond hZ
  · rcases hs with ⟨A', ⟨A, ⟨c, r', t', hac, h₁, h₂, hsz, hA⟩, hA'⟩, hq⟩ | ⟨_, he⟩
    · exact absurd ⟨by omega, by omega⟩ hcond
    · exact he
end GlobalTheory.CompanionTheory.LeibOrd.Main
