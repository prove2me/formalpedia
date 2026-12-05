-- Prove2me | solution 1 for WeilConjectures.Etale.ProLim.cmp_bijective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:12:54.95938+00:00
-- url     : https://prove2.me/submissions/2fa728b5-2b68-4763-a789-61d62e608af3

import Mathlib
import Definitions.hex_a2.hex_3b.Def_WeilConjectures_Etale_ProLimitCartanHeavy2
import Definitions.hex_c4.hex_a1.Def_WeilConjectures_Etale_ProLimitCompareHeavy1
import Definitions.hex_f2.hex_84.Def_WeilConjectures_Etale_ProLimitCompareHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.ProLim.cmp_bijective`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

universe u

namespace ProLim

open Cech

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {Y : Scheme.{u}} {I : Type u} [SmallCategory I] [IsCofiltered I]
  {E : I ⥤ Y.Etale} {c : Cone (Ed E)} (hc : IsLimit c) (p : c.pt ⟶ Y)
  (hp : ∀ i, c.π.app i ≫ (E.obj i).hom = p)
  [∀ {i j : I} (a : i ⟶ j), IsAffineHom (E.map a).left]
  [∀ i, CompactSpace (E.obj i).left] [∀ i, QuasiSeparatedSpace (E.obj i).left]
  (i : I) (V : (E.obj i).left.Etale)

variable [CompactSpace V.left] [QuasiSeparatedSpace V.left]

include hc in

/-- Ext on a descended object over a limit is the colimit of Ext on the stages -/
theorem _root_.solution (hU : limObj (c := c) i V ∈ descB c) (q : ℕ) :
    ∀ G : Sheaf (Scheme.smallEtaleTopology Y) Ab.{u + 1},
      (∀ z, ∃ (l : Over i) (x : Ext (freeSheaf (Scheme.smallEtaleTopology Y) (stageObj i V l)) G q),
        cmp p hp i V q G l x = z) ∧
      (∀ (l : Over i) (x : Ext (freeSheaf (Scheme.smallEtaleTopology Y) (stageObj i V l)) G q),
        cmp p hp i V q G l x = 0 →
          ∃ (l₂ : Over i) (b : l₂ ⟶ l), (zeta i V b).comp x (zero_add q) = 0) := by
  induction q with
  | zero => exact fun G ↦ ⟨cmp_zero_surjective hc p hp i V G, cmp_zero_eq_zero hc p hp i V G⟩
  | succ q ih =>
    intro G
    let S := embSeq (Injective.ι G)
    have hS : S.ShortExact := embSeq_shortExact _
    have : Injective S.X₂ := inferInstanceAs (Injective (Injective.under G))
    let hLS := hS.map_of_exact (pstar p)
    have hcart := ext_pullback_injective hc p hp S.X₂ hU q
    constructor
    · intro z
      have hz : z.comp (Ext.mk₀ (S.map (pstar p)).f) (add_zero (q + 1)) = 0 :=
        @Subsingleton.elim _ hcart _ _
      obtain ⟨z₃, hz₃⟩ := Ext.covariant_sequence_exact₁ _ hLS z hz rfl
      obtain ⟨l, x₃, hx₃⟩ := (ih S.X₃).1 z₃
      exact ⟨l, x₃.comp hS.extClass rfl,
        (cmp_comp_extClass p hp i V q hS l x₃).trans (by rw [hx₃, hz₃])⟩
    · intro l x hx
      have hx₁ : x.comp (Ext.mk₀ S.f) (add_zero (q + 1)) = 0 := Ext.eq_zero_of_injective _
      obtain ⟨x₃, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS x hx₁ rfl
      replace hx := (cmp_comp_extClass p hp i V q hS l x₃).symm.trans hx
      obtain ⟨w, hw⟩ := Ext.covariant_sequence_exact₃ _ hLS _ rfl hx
      obtain ⟨l', w', rfl⟩ := (ih S.X₂).1 w
      let b₁ : IsCofiltered.min l l' ⟶ l := IsCofiltered.minToLeft _ _
      let b₂ : IsCofiltered.min l l' ⟶ l' := IsCofiltered.minToRight _ _
      let a := (zeta i V b₁).comp x₃ (zero_add q) -
        (zeta i V b₂).comp (w'.comp (Ext.mk₀ S.g) (add_zero q)) (zero_add q)
      have ha : cmp p hp i V q S.X₃ _ a = 0 := by
        rw [map_sub, cmp_trans, cmp_trans, cmp_comp_mk₀, sub_eq_zero]
        exact hw.symm
      obtain ⟨l₃, b₃, hb₃⟩ := (ih S.X₃).2 _ a ha
      have key : (zeta i V b₃).comp ((zeta i V b₁).comp x₃ (zero_add q)) (zero_add q) =
          (zeta i V b₃).comp ((zeta i V b₂).comp (w'.comp (Ext.mk₀ S.g) (add_zero q))
            (zero_add q)) (zero_add q) := by
        have := hb₃
        change ((zeta i V b₃).precomp _ (zero_add q)) a = 0 at this
        rw [map_sub, sub_eq_zero] at this
        exact this
      refine ⟨l₃, b₃ ≫ b₁, ?_⟩
      rw [zeta_comp, comp_comp_one, comp_comp_one, key, ← comp_comp_one, ← comp_comp_one,
        Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero, Ext.comp_zero,
        Ext.comp_zero]

end ProLim

end WeilConjectures.Etale
end

end
