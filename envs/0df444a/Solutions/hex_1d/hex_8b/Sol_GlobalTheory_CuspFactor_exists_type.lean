-- Prove2me | solution 1 for GlobalTheory.CuspFactor.exists_type
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:30:23.111584+00:00
-- url     : https://prove2.me/submissions/860bcc76-b037-4b75-9aba-d2cc8666844d

import Mathlib
import Definitions.hex_b2.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockProductIsomorphism
import Definitions.hex_59.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockEmbeddingFactors
import Definitions.hex_25.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrrParIffCuspidalProduct
import Theorems.hex_2f.hex_86.Thm_GlobalTheory_CuspFactor_nontrivial_of_irr
import Theorems.hex_98.hex_30.Thm_GlobalTheory_CuspFactor_span_stable
import Theorems.hex_73.hex_66.Thm_GlobalTheory_CuspFactor_irr_of_atom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CuspFactor
open Formalism.L2.DIV GlobalTheory.FinGL GlobalTheory.IndefiniteRowSideFullHecke Representation
variable {G V W W' : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup W'] [Module ℂ W']
namespace GlobalTheory.CuspFactor
theorem _root_.solution {P : Type} [Group P] [Finite G] (σ : Representation ℂ P V) (hσ : σ.IsIrreducible) (φ : G →* P)
    (H : ∀ p : P, ∃ (g : G) (q : P), p = q * φ g ∧ ∀ x, σ (q * φ x) = σ (φ x * q)) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (ρ : Representation ℂ G W), ρ.IsIrreducible ∧
      BlockProductIsomorphism.IsIsotypicOf (show Representation ℂ G V from σ.comp φ) ρ := by
  let τ : Representation ℂ G V := σ.comp φ
  have := nontrivial_of_irr σ hσ
  have : Nontrivial τ.asModule := ‹Nontrivial V›
  obtain ⟨S₀, hS₀⟩ := IsAtomic.exists_atom (Submodule (MonoidAlgebra ℂ G) τ.asModule)
  have hS := (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := τ)).symm.isAtom_iff S₀ |>.2 hS₀
  set S := (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := τ)).symm S₀
  refine ⟨S.toSubmodule, inferInstance, inferInstance, S.toRepresentation, irr_of_atom τ S hS, ?_⟩
  let U : Subrepresentation σ := ⟨(spanRep τ S.toRepresentation).toSubmodule, fun p v hv => by
    obtain ⟨g, q, rfl, hq⟩ := H p
    rw [map_mul]
    exact span_stable τ S.toRepresentation ⟨σ q, fun x => by
      have := hq x
      rw [map_mul, map_mul] at this
      exact this⟩ ((spanRep τ S.toRepresentation).apply_mem_toSubmodule g hv)⟩
  rcases eq_bot_or_eq_top U with h | h
  · refine absurd (Subrepresentation.ext (eq_bot_iff.2 fun v hv => ?_)) hS.1
    have h2 : v ∈ U.toSubmodule :=
      Submodule.mem_iSup_of_mem (⟨S.toSubmodule.subtype, fun _ => rfl⟩ : IntertwiningMap S.toRepresentation τ)
        ⟨⟨v, hv⟩, rfl⟩
    rw [h] at h2
    exact h2
  · exact congrArg Subrepresentation.toSubmodule h
end GlobalTheory.CuspFactor
