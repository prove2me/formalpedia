-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Basis.exists_basis_after_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:27:41.444658+00:00
-- url     : https://prove2.me/submissions/718ad78c-fdd2-4fce-a2e2-758873c5ef0e

import Mathlib
import Definitions.hex_b4.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_IdealNormPrincipalInExtension
import Definitions.hex_d3.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrincipalExtensionProjectiveModule
import Theorems.hex_42.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_Basis_exists_ideal_cover
import Theorems.hex_6a.hex_e2.Thm_GlobalTheory_CompanionTheory_Ar_Basis_exists_extension_principal
import Theorems.hex_9c.hex_59.Thm_GlobalTheory_CompanionTheory_Ar_Basis_exists_spanning
import Theorems.hex_3b.hex_48.Thm_GlobalTheory_CompanionTheory_Ar_Basis_linearIndependent_of_span_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Basis
namespace GlobalTheory.CompanionTheory.Ar.Basis
theorem _root_.solution : ∀ (L : Type) [Field L] [NumberField L] (B : Type) [AddCommGroup B] [Module (𝓞 L) B] [Module.Finite (𝓞 L) B] [Module.Projective (𝓞 L) B] (I : Ideal (𝓞 L)), I ≠ ⊥ → ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (y : 𝓞 L'), I.map (algebraMap (𝓞 L) (𝓞 L')) = Ideal.span {y} ∧ ∀ (B' : Type) [AddCommGroup B'] [Module (𝓞 L') B'] [Module.Finite (𝓞 L') B'] [Module.Projective (𝓞 L') B'] (io : B →ₛₗ[algebraMap (𝓞 L) (𝓞 L')] B'), Submodule.span (𝓞 L') (Set.range io) = ⊤ → Module.finrank (𝓞 L') B' = Module.finrank (𝓞 L) B → ∃ e : Fin (Module.finrank (𝓞 L') B') → B', LinearIndependent (𝓞 L') e ∧ Submodule.span (𝓞 L') (Set.range e) = ⊤ := by
  intro L _ _ B _ _ _ _ I hI
  haveI : Module.IsTorsionFree (𝓞 L) B := Module.Flat.isTorsionFree
  obtain ⟨ι, _, J, b, hc, hJ, hsup⟩ := exists_ideal_cover (Module.finrank (𝓞 L) B) B rfl
  obtain ⟨L', _, _, _, y, hy⟩ := exists_extension_principal L (fun o : Option ι => o.elim I J)
    (by rintro (_ | i); exacts [hI, hJ i])
  refine ⟨L', inferInstance, inferInstance, inferInstance, y none, (hy none).2, ?_⟩
  intro B' _ _ _ _ io hspan hrk
  haveI : Module.IsTorsionFree (𝓞 L') B' := Module.Flat.isTorsionFree
  obtain ⟨e, he⟩ := exists_spanning (algebraMap (𝓞 L) (𝓞 L')) J b hsup io hspan
    (fun i => y (some i)) (fun i => (hy (some i)).1) (fun i => (hy (some i)).2)
  have hli : LinearIndependent (𝓞 L') e :=
    linearIndependent_of_span_card e he (hc.trans hrk.symm)
  let ε : Fin (Module.finrank (𝓞 L') B') ≃ ι :=
    (Fintype.equivFinOfCardEq (hc.trans hrk.symm)).symm
  refine ⟨e ∘ ε, hli.comp _ ε.injective, ?_⟩
  rw [Set.range_comp, ε.surjective.range_eq, Set.image_univ, he]
end GlobalTheory.CompanionTheory.Ar.Basis
