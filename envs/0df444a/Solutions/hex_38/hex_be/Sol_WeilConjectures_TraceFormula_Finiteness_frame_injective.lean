-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.frame_injective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:29:28.763152+00:00
-- url     : https://prove2.me/submissions/bf97b8f1-5d6b-4b41-80db-b3630b69e191

import Mathlib
import Definitions.hex_7c.hex_3d.Def_WeilConjectures_TraceFormula_FinitenessCoverAffineRepr3
import Theorems.hex_65.hex_f2.Thm_WeilConjectures_TraceFormula_Finiteness_eq_of_qf_hf

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.frame_injective`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.Torsor

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {R : Type u} [CommRing R] {Z : Scheme.{u}} {θ : Z ≅ SpecR R}
  {L : SmallEtaleAbelianSheaf Z} {M₀ : Type u} [AddCommGroup M₀] [Finite M₀]
  [Fintype (AddAut M₀)] [DecidableEq (AddAut M₀)]
  {S : Type u} [CommRing S] [Algebra R S] [Algebra.Etale R S] [Module.FaithfullyFlat R S]
  {x : M₀ →+ Γs L (obj θ S)}

/-- Maps to the descended cover are determined by the pulled-back frame -/
theorem _root_.solution (hx : IsFrame x) {z : M₀ →+ Γs L (obj θ (Cf hx))}
    (hz : frRes z (pf hx) = zS hx) {W : Z.Etale} (t₁ t₂ : W ⟶ obj θ (Cf hx))
    (h : frRes z t₁ = frRes z t₂) : t₁ = t₂ := by
  let τ := fun t : W ⟶ obj θ (Cf hx) ↦ pairHom2 (kS θ S W) (rS θ S W ≫ t)
  have hτ : ∀ t, frRes (zS hx) (τ t) = frRes (frRes z t) (rS θ S W) := by
    intro t
    rw [← hz, frRes_frRes, frRes_frRes]
    congr 1
    exact pairHom2_inr _ _
  have h1 : lcComap (τ t₁) (hf hx) = lcComap (τ t₂) (hf hx) := by
    apply injective_frSmul (hx.restrict (kS θ S W))
    rw [← frRes_zS_pair, ← frRes_zS_pair]
    change frRes (zS hx) (τ t₁) = frRes (zS hx) (τ t₂)
    rw [hτ, hτ, h]
  have h2 : τ t₁ = τ t₂ := eq_of_qf_hf hx _ _ ((pairHom2_inl _ _).trans (pairHom2_inl _ _).symm)
    fun y ↦ DFunLike.congr_fun h1 y
  have h3 : rS θ S W ≫ t₁ = rS θ S W ≫ t₂ := by
    rw [← pairHom2_inr (kS θ S W) (rS θ S W ≫ t₁), ← pairHom2_inr (kS θ S W) (rS θ S W ≫ t₂)]
    exact congrArg (· ≫ _) h2
  apply MorphismProperty.Over.Hom.ext
  have h4 : f₁S θ S W ≫ t₁.left = f₁S θ S W ≫ t₂.left := congrArg (fun k ↦ k.left) h3
  exact (cancel_epi _).1 h4

end WeilConjectures.TraceFormula.Finiteness
end

end
