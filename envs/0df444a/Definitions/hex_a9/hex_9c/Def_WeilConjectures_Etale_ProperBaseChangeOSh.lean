-- Prove2me | Definitions.hex_a9.hex_9c.Def_WeilConjectures_Etale_ProperBaseChangeOSh
-- name    : WeilConjectures_Etale_ProperBaseChangeOSh
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T22:00:35.51216+00:00
-- url     : https://prove2.me/theorems/a99cb32f-f98d-5ffe-861c-3352aab52b0d
-- title:
--   Composing base changes of étale neighbourhoods
-- statement:
--   - For $a:X_2\to X_1$, $b:X_1\to X_0$ and a geometric point $t$ of $X_2$, `bcNComp` compares the iterated base change of an étale neighbourhood of $(b\circ a)\circ t$ with its base change along $b\circ a$.
--   - Bijectivity of restriction maps on cohomology is invariant under isomorphism of sheaves (`bijective_res_of_iso`).
--
--   **Formalization Note.** Some declarations of this bundle carry a local limit `set_option maxHeartbeats 400000 in`.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_79.hex_b9.Def_WeilConjectures_TraceFormula_FinitenessNoethClosedBC

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Composing base changes of étale neighbourhoods -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite Abelian

namespace WeilConjectures.Etale.ProperBaseChange

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk ProLim CohPb

set_option backward.isDefEq.respectTransparency.types false

section Comp

variable {X₀ X₁ X₂ : Scheme.{0}} (a : X₂ ⟶ X₁) (b : X₁ ⟶ X₀) {Ω : Type} [Field Ω]
  [IsSepClosed Ω] (t : Spec (.of Ω) ⟶ X₂)

set_option maxHeartbeats 400000 in

lemma bcNComp_cond (V : Nbhd ((t ≫ a) ≫ b)) :
    ((ShStalk.bcN a t).obj ((ShStalk.bcN b (t ≫ a)).obj V)).2.left ≫
        (pullbackLeftPullbackSndIso V.1.hom b a).hom =
      ((ShStalk.bcN (a ≫ b) t).obj V).2.left := by
  have hy : (fiberCompEquiv b (t ≫ a) V.1 V.2).left ≫ pullback.fst V.1.hom b = V.2.left :=
    congrArg (fun φ ↦ φ.left) ((fiberCompEquiv b (t ≫ a) V.1).left_inv V.2)
  have hx₁ : ((ShStalk.bcN a t).obj ((ShStalk.bcN b (t ≫ a)).obj V)).2.left ≫
      pullback.fst (pullback.snd V.1.hom b) a = (fiberCompEquiv b (t ≫ a) V.1 V.2).left :=
    congrArg (fun φ ↦ φ.left)
      ((fiberCompEquiv a t ((ShStalk.bcN b (t ≫ a)).obj V).1).left_inv
        (fiberCompEquiv b (t ≫ a) V.1 V.2))
  have hx₁' : ((ShStalk.bcN a t).obj ((ShStalk.bcN b (t ≫ a)).obj V)).2.left ≫
      pullback.snd (pullback.snd V.1.hom b) a = t :=
    Over.w ((ShStalk.bcN a t).obj ((ShStalk.bcN b (t ≫ a)).obj V)).2
  have hx₂ : ((ShStalk.bcN (a ≫ b) t).obj V).2.left ≫ pullback.fst V.1.hom (a ≫ b) = V.2.left :=
    congrArg (fun φ ↦ φ.left) ((fiberCompEquiv (a ≫ b) t V.1).left_inv V.2)
  have hx₂' : ((ShStalk.bcN (a ≫ b) t).obj V).2.left ≫ pullback.snd V.1.hom (a ≫ b) = t :=
    Over.w ((ShStalk.bcN (a ≫ b) t).obj V).2
  apply pullback.hom_ext
  · refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans (congrArg (fun k ↦ ((ShStalk.bcN a t).obj ((ShStalk.bcN b (t ≫ a)).obj V)).2.left ≫ k)
      (pullbackLeftPullbackSndIso_hom_fst V.1.hom b a)) ?_
    exact ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ pullback.fst V.1.hom b) hx₁).trans hy)).trans hx₂.symm
  · refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans (congrArg (fun k ↦ ((ShStalk.bcN a t).obj ((ShStalk.bcN b (t ≫ a)).obj V)).2.left ≫ k)
      (pullbackLeftPullbackSndIso_hom_snd V.1.hom b a)) ?_
    exact hx₁'.trans hx₂'.symm

set_option maxHeartbeats 400000 in

/-- The comparison between iterated and composite base change of étale neighbourhoods. -/
def bcNComp (V : Nbhd ((t ≫ a) ≫ b)) :
    (ShStalk.bcN a t).obj ((ShStalk.bcN b (t ≫ a)).obj V) ⟶ (ShStalk.bcN (a ≫ b) t).obj V :=
  ⟨MorphismProperty.Over.homMk (pullbackLeftPullbackSndIso V.1.hom b a).hom
      (pullbackLeftPullbackSndIso_hom_snd _ _ _) trivial,
    Over.OverMorphism.ext (bcNComp_cond a b t V)⟩

end Comp

section Paste

variable {X X₁ X₂ Y Y₁ Y₂ : Scheme.{0}} {f : Y ⟶ X} {g₁ : X₁ ⟶ X} {f₁ : Y₁ ⟶ X₁} {g₁' : Y₁ ⟶ Y}
  (h₁ : IsPullback g₁' f₁ f g₁) {g₂ : X₂ ⟶ X₁} {f₂ : Y₂ ⟶ X₂} {g₂' : Y₂ ⟶ Y₁}
  (h₂ : IsPullback g₂' f₂ f₁ g₂) [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f₁]
  [QuasiSeparated f₁] [QuasiCompact f₂] [QuasiSeparated f₂] {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (t : Spec (.of Ω) ⟶ X₂)

end Paste

section Converse

variable {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f']
  [QuasiSeparated f']

end Converse

lemma bijective_res_of_iso {X Z : Scheme.{0}} (i : Z ⟶ X) {F F' : SmallEtaleAbelianSheaf X}
    (e : F ≅ F') (q : ℕ) (hF : Function.Bijective (GabberAffine.res i F q)) :
    Function.Bijective (GabberAffine.res i F' q) := by
  have hc : ⇑(GabberAffine.res i F' q) ∘ (fun z ↦ z.comp (Ext.mk₀ e.hom) (add_zero q)) =
      (fun z ↦ z.comp (Ext.mk₀ ((smallEtalePullback i).mapIso e).hom) (add_zero q)) ∘
        ⇑(GabberAffine.res i F q) :=
    funext fun x ↦ Gabber.res_comp_mk₀ _ _ e.hom q x
  have hb := (CohPb.ext_postcomp_bijective ((smallEtalePullback i).mapIso e) q).comp hF
  rw [← hc] at hb
  exact (Function.Bijective.of_comp_iff _ (CohPb.ext_postcomp_bijective e q)).1 hb

end WeilConjectures.Etale.ProperBaseChange


