-- Prove2me | Definitions.hex_ba.hex_62.Def_WeilConjectures_Etale_DivisorSequence
-- name    : WeilConjectures_Etale_DivisorSequence
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:39:55.479174+00:00
-- url     : https://prove2.me/theorems/ba62dc9b-ef98-5bd8-b6fd-07ae0e732f48
-- title:
--   Cohomology of a sheaf with an acyclic resolution of length one
-- statement:
--   Let $0\to F\to G\to D\to0$ be a short exact sequence of abelian sheaves on a site with a terminal object $T$. `boundary`: the connecting map $D(T)\to H^1(F)$; its kernel is the image of $G(T)$, and it is surjective when $H^1(G)=0$, so that `H1Equiv` identifies $H^1(F)$ with $D(T)/\operatorname{im}G(T)$. If $H^{n+2}(G)=0$ and $H^{n+1}(D)=0$, then $H^{n+2}(F)=0$.
-- source:
--   Auxiliary material of this formalization (sheaf cohomology), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_74.hex_0d.Def_WeilConjectures_Etale_FreeSheaf

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Cohomology of a sheaf with an acyclic resolution of length one -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian

namespace WeilConjectures.Etale

universe u

variable {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
  [HasSheafify J Ab.{u + 1}] [HasExt.{u + 1} (Sheaf J Ab.{u + 1})]
  {S : ShortComplex (Sheaf J Ab.{u + 1})} (hS : S.ShortExact)

include hS in

theorem H_subsingleton_of_acyclic (n : ℕ) (hG : Subsingleton (S.X₂.H (n + 2)))
    (hD : Subsingleton (S.X₃.H (n + 1))) : Subsingleton (S.X₁.H (n + 2)) := by
  refine ⟨fun x y ↦ ?_⟩
  have key : ∀ z : S.X₁.H (n + 2), z = 0 := fun z ↦ by
    obtain ⟨z₃, hz₃⟩ := Ext.covariant_sequence_exact₁ _ hS z (Subsingleton.elim _ _)
      (show n + 1 + 1 = n + 2 by omega)
    have h3 : z₃ = 0 := Subsingleton.elim (α := S.X₃.H (n + 1)) _ _
    rw [← hz₃, h3, Ext.zero_comp]
  rw [key x, key y]

variable {T : C} (hT : IsTerminal T)

/-- The connecting map `D(T) → H¹(F)` of a short exact sequence of sheaves. -/
def boundary : ToType (S.X₃.obj.obj (op T)) →+ S.X₁.H 1 where
  toFun x := ((Sheaf.H.equiv₀ S.X₃ hT).symm x).comp hS.extClass (zero_add 1)
  map_zero' := by rw [map_zero, Ext.zero_comp]
  map_add' x y := by rw [map_add, Ext.add_comp]

lemma boundary_surjective (h1 : Subsingleton (S.X₂.H 1)) :
    Function.Surjective (boundary hS hT) := by
  intro z
  obtain ⟨z₃, hz₃⟩ := Ext.covariant_sequence_exact₁ _ hS z (Subsingleton.elim _ _) (zero_add 1)
  refine ⟨Sheaf.H.equiv₀ S.X₃ hT z₃, ?_⟩
  change ((Sheaf.H.equiv₀ S.X₃ hT).symm (Sheaf.H.equiv₀ S.X₃ hT z₃)).comp hS.extClass
    (zero_add 1) = z
  rw [AddEquiv.symm_apply_apply, hz₃]

lemma boundary_ker : (boundary hS hT).ker = (S.g.hom.app (op T)).hom.range := by
  ext x
  simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
  constructor
  · intro hx
    obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃ _ hS ((Sheaf.H.equiv₀ S.X₃ hT).symm x)
      (zero_add 1) hx
    refine ⟨Sheaf.H.equiv₀ S.X₂ hT x₂, ?_⟩
    rw [Sheaf.H.equiv₀_naturality]
    change (Sheaf.H.equiv₀ S.X₃ hT) (x₂.comp (Ext.mk₀ S.g) (add_zero 0)) = x
    rw [hx₂, AddEquiv.apply_symm_apply]
  · rintro ⟨y, rfl⟩
    change ((Sheaf.H.equiv₀ S.X₃ hT).symm (S.g.hom.app (op T) y)).comp hS.extClass
      (zero_add 1) = 0
    have hy : (Sheaf.H.equiv₀ S.X₃ hT).symm (S.g.hom.app (op T) y) =
        ((Sheaf.H.equiv₀ S.X₂ hT).symm y).comp (Ext.mk₀ S.g) (add_zero 0) := by
      apply (Sheaf.H.equiv₀ S.X₃ hT).injective
      rw [AddEquiv.apply_symm_apply]
      change _ = Sheaf.H.equiv₀ S.X₃ hT (Sheaf.H.map S.g 0 ((Sheaf.H.equiv₀ S.X₂ hT).symm y))
      rw [← Sheaf.H.equiv₀_naturality, AddEquiv.apply_symm_apply]
    rw [hy, Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]

/-- `H¹(F) ≃ D(T) / im G(T)` when `H¹(G) = 0`. -/
def H1Equiv (h1 : Subsingleton (S.X₂.H 1)) :
    (ToType (S.X₃.obj.obj (op T)) ⧸ (S.g.hom.app (op T)).hom.range) ≃+ S.X₁.H 1 :=
  (QuotientAddGroup.quotientAddEquivOfEq (boundary_ker hS hT).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (boundary_surjective hS hT h1))

end WeilConjectures.Etale


