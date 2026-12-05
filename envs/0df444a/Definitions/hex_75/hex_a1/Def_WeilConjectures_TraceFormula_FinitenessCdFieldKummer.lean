-- Prove2me | Definitions.hex_75.hex_a1.Def_WeilConjectures_TraceFormula_FinitenessCdFieldKummer
-- name    : WeilConjectures_TraceFormula_FinitenessCdFieldKummer
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:06:43.146486+00:00
-- url     : https://prove2.me/theorems/75a18331-3438-5c74-8988-8924c90f9f6f
-- title:
--   Vanishing for μ_ℓ through the Kummer sequence
-- statement:
--   Elementary vanishing lemmas (isomorphisms, zero sheaves, short exact sequences) and, for a field $E$ with a primitive $\ell$-th root of unity such that $H^{i+1}(\operatorname{Spec}E,\mathbb G_m)=0$ for all $i$: $H^{m+2}(\operatorname{Spec}E,\mathbb Z/\ell)=0$ (`subsingleton_H_constZN`), by the Kummer sequence.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 67.12 (tag 03RG), p. 109 ($H^q(\operatorname{Spec}K,\mathbb G_m)=0$ for $q\ge1$, $K$ of transcendence degree 1 over an algebraically closed field). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ba.hex_62.Def_WeilConjectures_Etale_DivisorSequence
import Definitions.hex_e7.hex_8f.Def_WeilConjectures_Etale_Kummer
import Definitions.hex_54.hex_c8.Def_WeilConjectures_Etale_RootsOfUnity
import Definitions.hex_5a.hex_ee.Def_WeilConjectures_Etale_TsenEtale

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Vanishing for μ_ℓ through the Kummer sequence -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale Abelian

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.GaloisCech

set_option backward.isDefEq.respectTransparency.types false

universe u

section Coh

variable {X : Scheme.{u}}

lemma subsingleton_H_of_iso {F G : SmallEtaleAbelianSheaf X} (e : F ≅ G) (n : ℕ)
    [Subsingleton (G.H n)] : Subsingleton (F.H n) := by
  refine ⟨fun x y ↦ ?_⟩
  have h : ∀ z : F.H n, z = (z.comp (Ext.mk₀ e.hom) (add_zero n)).comp (Ext.mk₀ e.inv)
      (add_zero n) := fun z ↦ by
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, e.hom_inv_id, Ext.comp_mk₀_id]
  rw [h x, h y, Subsingleton.elim (x.comp (Ext.mk₀ e.hom) (add_zero n))
    (y.comp (Ext.mk₀ e.hom) (add_zero n))]

lemma subsingleton_H_of_isZero {F : SmallEtaleAbelianSheaf X} (hF : IsZero F) (n : ℕ) :
    Subsingleton (F.H n) := by
  refine ⟨fun x y ↦ ?_⟩
  have h : ∀ z : F.H n, z = 0 := fun z ↦ by
    rw [← Ext.comp_mk₀_id z, hF.eq_of_src (𝟙 F) 0, Ext.mk₀_zero, Ext.comp_zero]
  rw [h x, h y]

lemma subsingleton_H_middle {S : ShortComplex (SmallEtaleAbelianSheaf X)} (hS : S.ShortExact)
    (n : ℕ) [Subsingleton (S.X₁.H n)] [Subsingleton (S.X₃.H n)] : Subsingleton (S.X₂.H n) := by
  refine ⟨fun x y ↦ ?_⟩
  have h : ∀ z : S.X₂.H n, z = 0 := fun z ↦ by
    obtain ⟨z₁, hz₁⟩ := Ext.covariant_sequence_exact₂ _ hS z (Subsingleton.elim _ _)
    rw [← hz₁, Subsingleton.elim z₁ 0, Ext.zero_comp]
  rw [h x, h y]

lemma isZero_of_subsingleton_sections {F : SmallEtaleAbelianSheaf X}
    (h : ∀ U : X.Etale, Subsingleton (ToType (F.obj.obj (op U)))) : IsZero F := by
  rw [IsZero.iff_id_eq_zero]
  ext U s
  exact (h U.unop).elim _ _

lemma subsingleton_sections_of_isZero {F : SmallEtaleAbelianSheaf X} (hF : IsZero F)
    (U : X.Etale) : Subsingleton (ToType (F.obj.obj (op U))) := by
  refine ⟨fun s t ↦ ?_⟩
  have h : ∀ r : ToType (F.obj.obj (op U)), r = 0 := fun r ↦ by
    have := congrArg (fun φ : F ⟶ F ↦ φ.hom.app (op U) r) (hF.eq_of_src (𝟙 F) 0)
    simpa using this
  rw [h s, h t]

end Coh

lemma isUnit_natCast_specK (E : Type) [Field E] (ℓ : ℕ) (hℓ : (ℓ : E) ≠ 0) :
    IsUnit (ℓ : Γ(SpecK E, ⊤)) := by
  have h : IsUnit (ℓ : E) := (isUnit_iff_ne_zero).2 hℓ
  have := h.map (Scheme.ΓSpecIso (CommRingCat.of E)).inv.hom
  rwa [map_natCast] at this

theorem subsingleton_H_constZN (E : Type) [Field E] (ℓ : ℕ) [NeZero ℓ] {ζ : E}
    (hζ : IsPrimitiveRoot ζ ℓ) (hT : ∀ i, Subsingleton ((Gm (SpecK E)).H (i + 1))) (m : ℕ) :
    Subsingleton ((constZN (SpecK E) ℓ).H (m + 2)) := by
  have hℓ : (ℓ : E) ≠ 0 := by
    have := hζ.neZero'
    exact NeZero.ne _
  have hμ : Subsingleton ((mu (SpecK E) ℓ).H (m + 2)) :=
    H_subsingleton_of_acyclic (Kummer.shortExact ℓ (isUnit_natCast_specK E ℓ hℓ)) m
      (hT (m + 1)) (hT m)
  exact subsingleton_H_of_iso (constIsoMu (𝟙 (SpecK E)) ℓ hζ) (m + 2)

end WeilConjectures.TraceFormula.Finiteness


