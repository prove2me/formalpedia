-- Prove2me | solution 1 for GlobalTheory.FrameChange.ptF_frame_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:26:57.678902+00:00
-- url     : https://prove2.me/submissions/d5fb2c34-e6f4-4555-9d18-6c2c8e5fb91e

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_f9.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactSubgroupsActOnFockVectorsAllSignatures
import Definitions.hex_f1.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorFrameChangeSameCartan
import Theorems.hex_38.hex_2a.Thm_GlobalTheory_FrameChange_ptF_sub
import Theorems.hex_8e.hex_86.Thm_GlobalTheory_FrameChange_sub_comp
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory GlobalTheory.FrameChange
namespace GlobalTheory.FrameChange
theorem _root_.solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D), IsStdChar D ψ (-1) → IsInfFam θ → ∀ (V W : HSp D) (A A' : Fr V) (B B' : Fr W), (∀ τ, A'.cart τ = A.cart τ) → (∀ τ, B'.cart τ = B.cart τ) → ∃ j : PolF D W.rank V.rank ≃ₗ[ℂ] PolF D W.rank V.rank, ∀ f, IsThetaFunO ψ V W f → ∀ P, ptF ψ θ A' B' f (j P) = ptF ψ θ A B f P := by
  intro D ψ θ hψ hθ V W A A' B B' hA hB
  let e : PolF D W.rank V.rank ≃ₐ[ℂ] PolF D W.rank V.rank :=
    AlgEquiv.ofAlgHom (sub A' A B' B) (sub A A' B B') (sub_comp A' A B' B (fun τ => (hA τ).symm) fun τ => (hB τ).symm)
      (sub_comp A A' B B' hA hB)
  refine ⟨e.toLinearEquiv, fun f hf P => ?_⟩
  exact (ptF_sub hψ hθ A' A B' B (fun τ => (hA τ).symm) (fun τ => (hB τ).symm) hf P).symm
end GlobalTheory.FrameChange
