-- Prove2me | Definitions.hex_bd.hex_8f.Def_WeilConjectures_PoincareDuality_TraceFKHigherGlobalSectionGeometric
-- name    : WeilConjectures_PoincareDuality_TraceFKHigherGlobalSectionGeometric
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:45:24.62139+00:00
-- url     : https://prove2.me/theorems/bd8f2730-6a11-50f0-9eec-c3adfb5c00ee
-- title:
--   Higher direct images to a separably closed point
-- statement:
--   For $f:Y\to\operatorname{Spec}K$ with $K$ separably closed, $H^q(Y,F)\to\Gamma(R^qf_*F)$ is bijective.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7a.hex_9a.Def_WeilConjectures_Etale_RfShriekField
import Definitions.hex_e6.hex_71.Def_WeilConjectures_PoincareDuality_TraceFKHigherGlobalSectionGerm

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Higher direct images to a separably closed point -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
open WeilConjectures.HigherDirectImage.Sp (tP)
open WeilConjectures.HigherDirectImage.Curve (bcTopIsTerminal)

namespace WeilConjectures.PoincareDuality.TraceFK

variable {K : Type} [Field K] [IsSepClosed K]

set_option backward.isDefEq.respectTransparency.types false in

theorem isIso_germ_topEtale_id (P : (SmallEtaleSite (Spec (.of K)))ᵒᵖ ⥤ Ab.{1}) :
    IsIso ((Scheme.pointSmallEtale (𝟙 (Spec (.of K)))).toPresheafFiber (topEtale _)
      (tP (𝟙 (Spec (.of K)))) P) := by
  let S := Spec (.of K)
  let Φ := Scheme.pointSmallEtale (𝟙 S)
  let i : Φ.fiber.Elements := ⟨topEtale S, tP (𝟙 S)⟩
  have hi : IsInitial i := by
    let lift (j : Φ.fiber.Elements) : topEtale S ⟶ j.1 :=
      MorphismProperty.Over.homMk j.2.left (Over.w j.2) trivial
    refine IsInitial.ofUniqueHom (fun j ↦ CategoryOfElements.homMk i j (lift j) ?_) ?_
    · apply Over.OverMorphism.ext
      exact Category.id_comp _
    · intro j u
      apply CategoryOfElements.ext
      apply MorphismProperty.Over.Hom.ext
      have he := congrArg (fun a ↦ Over.Hom.left a) u.property
      change 𝟙 S ≫ u.val.left = j.2.left at he
      exact (Category.id_comp _).symm.trans he
  exact (Φ.isColimitPresheafFiberCocone P).isIso_ι_app_of_isTerminal _ hi.op

set_option backward.isDefEq.respectTransparency.types false in

theorem bijective_higherGlobalSection_sepClosed {Y : Scheme.{0}} (f : Y ⟶ Spec (.of K))
    (q : ℕ) (F : SmallEtaleAbelianSheaf Y) :
    Function.Bijective (higherGlobalSection f q
      (F := F)) := by
  let S := Spec (.of K)
  let J := smallEtaleSiteTopology S
  let P := relHPre f q F
  have hi := RfShriek.injective_toSheafify_termObj P
  have hs : Function.Surjective ((toSheafify J P).app (op (topEtale S))) := by
    intro z
    have : Presheaf.IsLocallySurjective J (toSheafify J P) :=
      Presheaf.isLocallySurjective_toSheafify' J P
    obtain ⟨x, hx⟩ := id_mem_of_mem (Presheaf.imageSieve_mem J (toSheafify J P) z)
    have hid : (sheafify J P).map (𝟙 (termObj S)).op = 𝟙 _ :=
      (congrArg (fun f ↦ (sheafify J P).map f) (op_id (X := termObj S))).trans
        ((sheafify J P).map_id (op (termObj S)))
    exact ⟨x, hx.trans ((ConcreteCategory.congr_hom hid z).trans (ConcreteCategory.id_apply _))⟩
  let e := (freeSheafFunctor (smallEtaleSiteTopology Y)).mapIso
    ((bcTopIsTerminal f).uniqueUpToIso (termIsTerminal Y))
  have hb : Function.Bijective ((toSheafify J P).app (op (topEtale S))) := ⟨hi, hs⟩
  exact hb.comp (extPrecompIso e F q).bijective

end WeilConjectures.PoincareDuality.TraceFK


