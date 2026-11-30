-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeibOrd.ses_twAct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:07:17.971909+00:00
-- url     : https://prove2.me/submissions/33b89839-d90c-4d76-93b9-1e470b1b7ff8

import Mathlib
import Definitions.hex_11.hex_49.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_LeibnizOrders_PhiPG0
import Definitions.hex_d9.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicPsiMinusExactStatement
import Definitions.hex_f4.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicPhiMinusExactStatement
import Definitions.hex_51.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothPhiMinusStatement
import Definitions.hex_29.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothPsiMinusStatement
import Definitions.hex_db.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothSmInd
import Definitions.hex_7a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsingletonOfGiso
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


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
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {G M V₁ V₂ V₃ : Type} [Group G] [Group M] [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    [AddCommGroup V₃] [Module ℂ V₃]
namespace GlobalTheory.CompanionTheory.LeibOrd
theorem _root_.solution {ρ₁ : Representation ℂ G V₁} {ρ₂ : Representation ℂ G V₂} {ρ₃ : Representation ℂ G V₃}
    (N : Subgroup G) (θ : N →* ℂˣ) (s : M →* G)
    (hs : ∀ (m : M) (n : N), ∃ h : s m * (n : G) * (s m)⁻¹ ∈ N, θ ⟨_, h⟩ = θ n)
    (f : V₁ →ₗ[ℂ] V₂) (g : V₂ →ₗ[ℂ] V₃) (hf : ∀ x v, f (ρ₁ x v) = ρ₂ x (f v)) (hg : ∀ x v, g (ρ₂ x v) = ρ₃ x (g v))
    (hsurj : Function.Surjective g)
    (h0 : LinearMap.ker (twMap ρ₁ ρ₂ N θ f hf) = ⊥)
    (h1 : LinearMap.range (twMap ρ₁ ρ₂ N θ f hf) = LinearMap.ker (twMap ρ₂ ρ₃ N θ g hg)) :
    Ses (twAct ρ₁ N θ s hs) (twAct ρ₂ N θ s hs) (twAct ρ₃ N θ s hs) := by
  refine ⟨twMap ρ₁ ρ₂ N θ f hf, twMap ρ₂ ρ₃ N θ g hg, fun x v => ?_, fun x v => ?_, LinearMap.ker_eq_bot.1 h0, ?_, h1⟩
  · induction v using Submodule.Quotient.induction_on with
    | H v => exact congrArg Submodule.Quotient.mk (hf (s x) v)
  · induction v using Submodule.Quotient.induction_on with
    | H v => exact congrArg Submodule.Quotient.mk (hg (s x) v)
  · intro y
    induction y using Submodule.Quotient.induction_on with
    | H y =>
      obtain ⟨v, rfl⟩ := hsurj y
      exact ⟨Submodule.Quotient.mk v, rfl⟩
end GlobalTheory.CompanionTheory.LeibOrd
