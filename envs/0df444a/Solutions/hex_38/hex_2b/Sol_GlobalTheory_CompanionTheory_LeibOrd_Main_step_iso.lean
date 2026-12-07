-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeibOrd.Main.step_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:18:37.787838+00:00
-- url     : https://prove2.me/submissions/09acdb2a-0ac6-408b-b9bb-72ccf5d3c4fc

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
import Theorems.hex_23.hex_fb.Thm_GlobalTheory_CompanionTheory_LeibOrd_Main_tw_prod
import Theorems.hex_36.hex_d7.Thm_GlobalTheory_CompanionTheory_LeibOrd_Main_tw_tw
import Theorems.hex_18.hex_30.Thm_Formalism_DivisionValues_Rb_tw_tw
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_4e.hex_92.Thm_GlobalTheory_CompanionTheory_LeibOrd_Chain_tw
import Theorems.hex_26.hex_f0.Thm_GlobalTheory_CompanionTheory_LeibOrd_DerivTw_tw_tw
import Theorems.hex_1a.hex_01.Thm_GlobalTheory_CompanionTheory_LeibOrd_giso_cast
import Theorems.hex_13.hex_c4.Thm_GlobalTheory_CompanionTheory_LeibOrd_giso_prod
import Theorems.hex_09.hex_63.Thm_GlobalTheory_CompanionTheory_LeibOrd_giso_refl
import Theorems.hex_e1.hex_9e.Thm_GlobalTheory_CompanionTheory_LeibOrd_giso_symm
import Theorems.hex_c9.hex_f3.Thm_GlobalTheory_CompanionTheory_LeibOrd_giso_trans
import Theorems.hex_05.hex_a1.Thm_GlobalTheory_CompanionTheory_LeibOrd_giso_tw
import Theorems.hex_04.hex_f4.Thm_GlobalTheory_CompanionTheory_LeibOrd_tw_cast
import Theorems.hex_db.hex_27.Thm_GlobalTheory_CuspRep_CGu_tw_tw
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_e2.hex_0e.Thm_GlobalTheory_LocGL_IsSpeh_tw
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
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.LeibOrd.Main
theorem _root_.solution (ψ : AddChar k Circle) {r' t' a c ℓ n : ℕ} (hac : a + c = ℓ) (B₁ : GRep k (r' + a))
    (B₂ : GRep k (t' + c)) (hs : r' + t' = n) :
    GIso ((((dG ψ a B₁).prod (dG ψ c B₂)).cast hs).tw ((ℓ : ℝ) / 2))
      ((((derivB ψ a B₁).tw ((c : ℝ) / 2)).prod ((derivB ψ c B₂).tw ((a : ℝ) / 2))).cast hs) := by
  refine giso_trans (tw_cast hs _ _) (giso_cast hs ?_)
  refine giso_trans (tw_prod _ _ _) (giso_prod ?_ ?_)
  · refine giso_symm (giso_trans (giso_tw _ (derivB_iso ψ a B₁)) (giso_trans (tw_tw _ _ _) ?_))
    have : (a : ℝ) / 2 + (c : ℝ) / 2 = (ℓ : ℝ) / 2 := by subst hac; push_cast; ring
    rw [this]; exact giso_refl _
  · refine giso_symm (giso_trans (giso_tw _ (derivB_iso ψ c B₂)) (giso_trans (tw_tw _ _ _) ?_))
    have : (c : ℝ) / 2 + (a : ℝ) / 2 = (ℓ : ℝ) / 2 := by subst hac; push_cast; ring
    rw [this]; exact giso_refl _
end GlobalTheory.CompanionTheory.LeibOrd.Main
