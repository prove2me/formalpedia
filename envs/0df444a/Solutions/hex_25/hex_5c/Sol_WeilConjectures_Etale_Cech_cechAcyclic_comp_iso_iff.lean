-- Prove2me | solution 1 for WeilConjectures.Etale.Cech.cechAcyclic_comp_iso_iff
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-28T17:42:47.199662+00:00
-- url     : https://prove2.me/submissions/adb2e96e-d580-422b-8eca-b1a07d7f940f

import Mathlib
import Definitions.hex_76.hex_97.Def_WeilConjectures_Etale_Cech
import Definitions.hex_8c.hex_56.Def_WeilConjectures_Etale_CechTransport

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.Cech.cechAcyclic_comp_iso_iff`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace WeilConjectures.Etale.Cech

set_option backward.isDefEq.respectTransparency.types false

universe w v v' u u'

variable {C : Type u} [Category.{v} C] [HasFiniteWidePullbacks C]
  {C' : Type u'} [Category.{v'} C'] [HasFiniteWidePullbacks C']

section Equiv

variable {U : C} (𝒰 : Family.{w} U) {U' : C'} {V' : 𝒰.ι → C'} {π' : ∀ i, V' i ⟶ U'}
  (F : Cᵒᵖ ⥤ AddCommGrpCat.{w}) (F' : C'ᵒᵖ ⥤ AddCommGrpCat.{w})

variable {𝒰 F F'}
  (θ : ∀ {n : ℕ} (σ : Fin (n + 1) → 𝒰.ι),
    ToType (F'.obj (op (nerve (fam' 𝒰 V' π') σ))) ≃+ ToType (F.obj (op (nerve 𝒰 σ))))
  (hθ : ∀ {m n : ℕ} (σ : Fin (n + 1) → 𝒰.ι) (τ : Fin (m + 1) → Fin (n + 1)) x,
    θ σ (F'.map (nerveMap (fam' 𝒰 V' π') σ τ).op x) = F.map (nerveMap 𝒰 σ τ).op (θ (σ ∘ τ) x))

end Equiv

section Map

variable (G : C ⥤ C') [∀ n : ℕ, PreservesLimitsOfShape (WidePullbackShape (Fin (n + 1))) G]
  {U : C} (𝒰 : Family.{w} U)

variable (F : C'ᵒᵖ ⥤ AddCommGrpCat.{w})

end Map

section CompIso

variable {U U' : C} (𝒰 : Family.{w} U') (e : U' ≅ U)

variable (F : Cᵒᵖ ⥤ AddCommGrpCat.{w})

/-- Čech acyclicity is invariant under composing the family with an isomorphism of the target -/
theorem _root_.solution : CechAcyclic (compFam 𝒰 e) F ↔ CechAcyclic 𝒰 F := by
  let θ : ∀ {n : ℕ} (σ : Fin (n + 1) → 𝒰.ι),
      ToType (F.obj (op (nerve (compFam 𝒰 e) σ))) ≃+ ToType (F.obj (op (nerve 𝒰 σ))) :=
    fun σ ↦ (F.mapIso (compNerveIso 𝒰 e σ).op).addCommGroupIsoToAddEquiv
  have hθ : ∀ {m n : ℕ} (σ : Fin (n + 1) → 𝒰.ι) (τ : Fin (m + 1) → Fin (n + 1)) x,
      θ σ (F.map (nerveMap (compFam 𝒰 e) σ τ).op x) = F.map (nerveMap 𝒰 σ τ).op (θ (σ ∘ τ) x) := by
    intro m n σ τ x
    change F.map (compNerveHom 𝒰 e σ).op (F.map (nerveMap (compFam 𝒰 e) σ τ).op x) =
      F.map (nerveMap 𝒰 σ τ).op (F.map (compNerveHom 𝒰 e (σ ∘ τ)).op x)
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← F.map_comp, ← F.map_comp,
      ← op_comp, ← op_comp, compNerveHom_naturality]
  constructor
  · exact cechAcyclic_of_equiv (fun σ ↦ θ σ) (fun σ τ x ↦ hθ σ τ x)
  · intro h
    refine cechAcyclic_of_equiv (𝒰 := compFam 𝒰 e) (V' := 𝒰.V) (π' := 𝒰.π)
      (fun σ ↦ (θ σ).symm) (fun σ τ x ↦ ?_) h
    apply (θ σ).injective
    rw [AddEquiv.apply_symm_apply, hθ, AddEquiv.apply_symm_apply]

end CompIso

end WeilConjectures.Etale.Cech
end

end
