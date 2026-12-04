-- Prove2me | solution 1 for GlobalTheory.HilbertModel.exists_lift_models_on
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:58:18.283601+00:00
-- url     : https://prove2.me/submissions/4c8587d1-f500-44c9-945a-ad2a4b155767

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_3b.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLiftModelsOn
import Theorems.hex_c1.hex_5f.Thm_GlobalTheory_HilbertModel_e_mem
import Theorems.hex_fd.hex_26.Thm_GlobalTheory_HilbertModel_exists_lift_fun

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.IndefR.Links
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.HilbertModel
variable {X : Type} [AddCommGroup X] [Module ℂ X] {M : HMod X} {V : Submodule ℂ X} {ip : X → X → ℂ}
variable {X' : Type} [AddCommGroup X'] [Module ℂ X'] {M' : HMod X'} {V' : Submodule ℂ X'} {ip' : X' → X' → ℂ}
namespace GlobalTheory.HilbertModel
theorem _root_.solution {σ : ℂ →+* ℂ} (hM : M.Is V ip) (hM' : M'.Is V' ip') (f : X → X')
    (hadd : ∀ x ∈ V, ∀ y ∈ V, f (x + y) = f x + f y) (hsmul : ∀ (c : ℂ), ∀ x ∈ V, f (c • x) = σ c • f x)
    (hf : ∀ x ∈ V, f x ∈ V') : ∃ g : M.H →ₛₗ[σ] M'.H, ∀ x, M'.e (g x) = f (M.e x) :=
  exists_lift_fun σ hM' (fun x => f (M.e x))
    (fun a b => by rw [map_add, hadd _ (e_mem hM a) _ (e_mem hM b)])
    (fun c a => by rw [map_smul, hsmul c _ (e_mem hM a)]) (fun a => hf _ (e_mem hM a))
end GlobalTheory.HilbertModel
