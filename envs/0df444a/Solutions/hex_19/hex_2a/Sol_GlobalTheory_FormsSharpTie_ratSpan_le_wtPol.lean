-- Prove2me | solution 1 for GlobalTheory.FormsSharpTie.ratSpan_le_wtPol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T21:01:55.62768+00:00
-- url     : https://prove2.me/submissions/2f47eb53-e771-481c-b920-0c1829c92485

import Mathlib
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaDistributionUnfolded
import Definitions.hex_31.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsMidLevIff
import Definitions.hex_a6.hex_14.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SharpPoly
import Definitions.hex_01.hex_c5.Def_Formalism_LocalToGlobal_InertKernelTheory_K2OfAgreements
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_c8.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormsSharpAtOfValTied
import Theorems.hex_19.hex_bf.Thm_GlobalTheory_FormsSharpTie_natW_antitone
import Theorems.hex_44.hex_78.Thm_Formalism_GradedWeylDivisibility_weylLeDual
import Theorems.hex_9d.hex_73.Thm_Formalism_L2_DIV_natW_antitone
import Theorems.hex_4e.hex_90.Thm_Formalism_L2_Ker_VV_le_WtPol
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_b2.hex_f3.Thm_GlobalTheory_KerWt_VV_le_WtPol
import Theorems.hex_c1.hex_bc.Thm_GlobalTheory_Published_span_map_delSq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FormsSharpTie
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Forms Formalism.L2.KerInert.K2
namespace GlobalTheory.FormsSharpTie
theorem _root_.solution (D : D7) {n : ℕ} (lam : D.what₂.Tau → DomWeight n) :
    ∀ P ∈ RatSpan D lam, P ∈ WtPol ℂ (fun τ r => (lam τ).natW r) := by
  intro P hP
  have hle : RatSpan D lam ≤ (WtPol ℂ (fun τ r => (lam τ).natW r)).toAddSubgroup := by
    unfold RatSpan
    rw [AddSubgroup.closure_le]
    rintro p ⟨r, f, hf, rfl⟩
    show _ ∈ WtPol ℂ _
    apply Submodule.smul_mem
    apply GlobalTheory.KerWt.VV_le_WtPol lam
    unfold Formalism.L2.DIV.VV Formalism.GradedWeylDivisibility.tensorLat
    apply Submodule.subset_span
    refine ⟨fun τ => MvPolynomial.map (Int.castRingHom ℂ) (f τ), fun τ => ?_, rfl⟩
    have h1 : MvPolynomial.map (Int.castRingHom ℂ) (f τ) ∈ delSq ℂ n (lam τ) := by
      rw [← GlobalTheory.Published.span_map_delSq ℤ ℂ (Int.castRingHom ℂ) n (lam τ)]
      exact Submodule.subset_span ⟨f τ, hf τ, rfl⟩
    exact Formalism.GradedWeylDivisibility.weylLeDual ℂ n n le_rfl _ (natW_antitone (lam τ)) h1
  exact hle hP
end GlobalTheory.FormsSharpTie
