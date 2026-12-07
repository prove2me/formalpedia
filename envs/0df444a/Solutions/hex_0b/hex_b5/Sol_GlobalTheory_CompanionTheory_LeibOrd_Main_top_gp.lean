-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeibOrd.Main.top_gp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:00:05.879001+00:00
-- url     : https://prove2.me/submissions/01f18b9d-6860-4119-a2bb-922ef6f22c30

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
import Theorems.hex_b1.hex_e9.Thm_GlobalTheory_CompanionTheory_LeibOrd_Main_gp_iso
import Theorems.hex_a7.hex_9f.Thm_GlobalTheory_CompanionTheory_LeibOrd_Main_gp_zero
import Theorems.hex_09.hex_63.Thm_GlobalTheory_CompanionTheory_LeibOrd_giso_refl
import Theorems.hex_7a.hex_f2.Thm_GlobalTheory_CompanionTheory_LeibOrd_isSmooth_gres
import Theorems.hex_3f.hex_88.Thm_GlobalTheory_CompanionTheory_LeibOrd_isSmooth_psiN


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
theorem _root_.solution (hPsi : PsiGP k) (hPhi : PhiGP k) (ψ : AddChar k Circle) (hc : Continuous ψ) (h1 : ψ ≠ 1)
    {i t n j : ℕ} (τ : MRep k i) (σ : GRep k (t + 1)) (e : i + t = n + j) (hτ : IsSmooth τ.ρ) (hσ : IsSmooth σ.ρ) :
    Top (RP ψ τ σ (j + 1)) (ZP i (t + 1) (j + 1)) 1 (dN ψ j (mcast e (prodGPn (psiN τ) (gres σ)))) := by
  by_cases hj : j ≤ t
  · obtain ⟨t, rfl⟩ : ∃ t', t = t' + j := ⟨t - j, by omega⟩
    have hN : i + t = n := by omega
    refine Or.inl ⟨_, ?_, gp_iso hPsi hPhi ψ hc h1 j t i (psiN τ) (gres σ) n hN e (isSmooth_psiN hτ) (isSmooth_gres hσ)⟩
    exact ⟨0, j + 1, i, t, rfl, by omega, rfl, rfl, hN, giso_refl _⟩
  · refine Or.inr ⟨?_, gp_zero hPhi ψ hc h1 t j i n (psiN τ) (gres σ) e (by omega) (isSmooth_psiN hτ) (isSmooth_gres hσ)⟩
    unfold ZP; omega
end GlobalTheory.CompanionTheory.LeibOrd.Main
