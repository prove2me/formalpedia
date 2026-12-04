-- Prove2me | solution 1 for GlobalTheory.IntTate.estimate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T20:40:15.945706+00:00
-- url     : https://prove2.me/submissions/a38b36c3-1b33-4669-b1ed-9fa9fa2d622d

import Mathlib
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_d7.hex_81.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_LocalFieldAutomorphisms_Inertia
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_66.hex_0c.Def_GroundTheory_PAdicHodge_AxLemma
import Definitions.hex_28.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormSubOnePowTotient
import Definitions.hex_ae.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralTateInertiaCyclotomicTwistTorsion
import Theorems.hex_f9.hex_d6.Thm_GlobalTheory_IntTate_bound
import Theorems.hex_cc.hex_fc.Thm_GlobalTheory_IntTate_decomp
import Theorems.hex_6e.hex_d4.Thm_GlobalTheory_IntTate_norm_emb
import Theorems.hex_ae.hex_9a.Thm_GlobalTheory_IntTate_emb_mem
import Theorems.hex_17.hex_88.Thm_GlobalTheory_IntTate_sp_stable
import Theorems.hex_48.hex_6b.Thm_GlobalTheory_IntTate_sp_fixed
import Theorems.hex_6c.hex_57.Thm_GlobalTheory_IntTate_sp_pow_le
import Theorems.hex_97.hex_48.Thm_UnitOfRootAlt_Bridge_CrisLoc_unitOfRootSeries_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.KZ GlobalTheory.Glue
noncomputable section
open GlobalTheory GlobalTheory.IntTate
open Polynomial GlobalTheory.CycTrace
variable {l : ℕ} [hl : Fact l.Prime] {W : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace GlobalTheory.IntTate
theorem _root_.solution (hW : IntVal W) (n m : ℕ) (z : PadicAlgCl l) (hz : IsPrimitiveRoot z (l ^ (n + m + 1)))
    (g : PadicAlgCl l ≃ₐ[W] PadicAlgCl l) (hg : g (z ^ l ^ m) = z ^ l ^ m) (c : ℤ_[l]) (y₀ y : PadicAlgCl l)
    (h₀ : y₀ ∈ sp W (z ^ l ^ m) fun _ => True) (hy : y ∈ sp W z fun _ => True) :
    ∃ b : PadicAlgCl l, ‖b - y₀‖ ≤ l * ‖y - y₀‖ ∧ ‖1 - c‖ * ‖b‖ ≤ l * ‖g y - emb l c * y‖ := by
  obtain ⟨b, hb, w, hw, rfl⟩ := decomp z (fun k => l ^ m ∣ k) y hy
  refine ⟨b, ?_, ?_⟩
  · have := bound hW n m z hz (b - y₀) w (sub_mem hb (sp_pow_le _ _ h₀)) hw
    rwa [sub_add_eq_add_sub] at this
  · have := bound hW n m z hz (emb l (1 - c) * b) (g w - emb l c * w)
      (Submodule.smul_mem _ (⟨_, emb_mem (1 - c)⟩ : W) hb)
      (sub_mem (sp_stable n m z hz g w hw) (Submodule.smul_mem _ (⟨_, emb_mem c⟩ : W) hw))
    rw [norm_mul, norm_emb] at this
    convert this using 3
    rw [map_add, sp_fixed _ z g hg b hb, map_sub, map_one]
    ring
end GlobalTheory.IntTate
