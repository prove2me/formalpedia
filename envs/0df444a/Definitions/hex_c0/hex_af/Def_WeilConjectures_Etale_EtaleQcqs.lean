-- Prove2me | Definitions.hex_c0.hex_af.Def_WeilConjectures_Etale_EtaleQcqs
-- name    : WeilConjectures_Etale_EtaleQcqs
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T07:16:18.155802+00:00
-- url     : https://prove2.me/theorems/c0afd094-7da2-4c4d-936a-6bd3bfb03391
-- title:
--   Quasi-compact quasi-separated objects of the small étale site
-- statement:
--   Let $X$ be a scheme. An object $W\to X$ of the small étale site is called qcqs here if the scheme $W$ is quasi-compact and quasi-separated.
--
--   - The property is invariant under isomorphism and stable under pullbacks in the small étale site.
--   - If $X$ itself is quasi-compact and quasi-separated, the terminal object is qcqs. Then the qcqs objects are stable under all finite limits, the full subcategory they form has finite limits, and its inclusion preserves them; in particular finite wide pullbacks of qcqs objects are qcqs.
--
--   The stability statements are registered as instances.
-- source:
--   Elementary; no published statement was used. Quasi-compact and quasi-separated schemes: Mathlib (`CompactSpace`, `QuasiSeparatedSpace`). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Quasi-compact quasi-separated objects of the small étale site -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

universe u

variable {X : Scheme.{u}}

variable (X) in

/-- The property of an object of the small étale site that its underlying scheme is quasi-compact and quasi-separated. -/
def qcqsProp : ObjectProperty X.Etale := fun W ↦ CompactSpace W.left ∧ QuasiSeparatedSpace W.left

lemma qcqs_of_iso_left {A B : Scheme.{u}} (e : A ≅ B) (h : CompactSpace B ∧ QuasiSeparatedSpace B) :
    CompactSpace A ∧ QuasiSeparatedSpace A := by
  obtain ⟨h₁, h₂⟩ := h
  exact ⟨(Scheme.homeoOfIso e.symm).compactSpace,
    quasiSeparatedSpace_of_quasiSeparated e.hom⟩

instance qcqsProp_isClosedUnderIsomorphisms : (qcqsProp X).IsClosedUnderIsomorphisms where
  of_iso {W W'} e h := by
    let e' : W'.left ≅ W.left := (Scheme.Etale.forget X ⋙ Over.forget X).mapIso e.symm
    exact qcqs_of_iso_left e' h

/-- The forgetful functor from the small étale site of `X` to schemes. -/
abbrev etForget (X : Scheme.{u}) : X.Etale ⥤ Scheme.{u} := Scheme.Etale.forget X ⋙ Over.forget X

lemma qcqs_pullback {A B C : Scheme.{u}} (f : A ⟶ C) (g : B ⟶ C) [CompactSpace A]
    [QuasiSeparatedSpace A] [CompactSpace B] [QuasiSeparatedSpace B] [QuasiSeparatedSpace C] :
    CompactSpace ↥(pullback f g) ∧ QuasiSeparatedSpace ↥(pullback f g) := by
  have : QuasiCompact f := quasiCompact_of_compactSpace _
  have : QuasiSeparated f := QuasiSeparated.of_quasiSeparatedSpace _
  refine ⟨inferInstance, ?_⟩
  exact quasiSeparatedSpace_of_quasiSeparated (pullback.snd f g)

instance qcqsProp_isClosedUnderLimitsOfShape_walkingCospan : (qcqsProp X).IsClosedUnderLimitsOfShape WalkingCospan := by
  refine ObjectProperty.IsClosedUnderLimitsOfShape.mk' ?_
  rintro _ ⟨F, hF⟩
  have hc' := isLimitOfPreserves (etForget X) (limit.isLimit F)
  let e : (limit F).left ≅ pullback ((etForget X).map (F.map WalkingCospan.Hom.inl))
      ((etForget X).map (F.map WalkingCospan.Hom.inr)) :=
    hc'.conePointUniqueUpToIso (limit.isLimit _) ≪≫ HasLimit.isoOfNatIso (diagramIsoCospan _)
  obtain ⟨h₁, h₂⟩ := hF WalkingCospan.left
  obtain ⟨h₃, h₄⟩ := hF WalkingCospan.right
  obtain ⟨h₅, h₆⟩ := hF WalkingCospan.one
  have h₁ : CompactSpace ((etForget X).obj (F.obj WalkingCospan.left)) := h₁
  have h₂ : QuasiSeparatedSpace ((etForget X).obj (F.obj WalkingCospan.left)) := h₂
  have h₃ : CompactSpace ((etForget X).obj (F.obj WalkingCospan.right)) := h₃
  have h₄ : QuasiSeparatedSpace ((etForget X).obj (F.obj WalkingCospan.right)) := h₄
  have h₆ : QuasiSeparatedSpace ((etForget X).obj (F.obj WalkingCospan.one)) := h₆
  exact qcqs_of_iso_left e (qcqs_pullback _ _)

variable [CompactSpace X] [QuasiSeparatedSpace X]

lemma qcqsProp_of_isTerminal {T : X.Etale} (hT : IsTerminal T) : qcqsProp X T := by
  have hT' : IsTerminal ((Scheme.Etale.forget X).obj T) := hT.isTerminalObj _ T
  let e : T.left ≅ X := (Over.forget X).mapIso (hT'.uniqueUpToIso Over.mkIdTerminal)
  exact qcqs_of_iso_left e ⟨inferInstance, inferInstance⟩

instance qcqsProp_isClosedUnderLimitsOfShape_discrete_pempty : (qcqsProp X).IsClosedUnderLimitsOfShape (Discrete PEmpty.{1}) := by
  refine ObjectProperty.IsClosedUnderLimitsOfShape.mk' ?_
  rintro _ ⟨F, -⟩
  exact qcqsProp_of_isTerminal (isLimitEmptyConeEquiv _ (limit.cone F) (asEmptyCone _) (Iso.refl _)
    (limit.isLimit F))

instance qcqsProp_fullSubcategory_hasFiniteLimits : HasFiniteLimits (qcqsProp X).FullSubcategory :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks

instance qcqsProp_ι_preservesLimitsOfShape_walkingCospan : PreservesLimitsOfShape WalkingCospan (qcqsProp X).ι :=
  inferInstance

instance qcqsProp_ι_preservesLimitsOfShape_discrete_pempty : PreservesLimitsOfShape (Discrete PEmpty.{1}) (qcqsProp X).ι :=
  inferInstance

instance qcqsProp_ι_preservesFiniteLimits : PreservesFiniteLimits (qcqsProp X).ι :=
  preservesFiniteLimits_of_preservesTerminal_and_pullbacks _

instance qcqsProp_isClosedUnderLimitsOfShape_of_finCategory (J : Type) [SmallCategory J] [FinCategory J] :
    (qcqsProp X).IsClosedUnderLimitsOfShape J :=
  ObjectProperty.isClosedUnderLimitsOfShape_of_preservesLimitsOfShape_ι _ _

lemma qcqs_widePullback {n : ℕ} (B : X.Etale) (W : Fin (n + 1) → X.Etale) (f : ∀ k, W k ⟶ B)
    (hB : qcqsProp X B) (hW : ∀ k, qcqsProp X (W k)) : qcqsProp X (widePullback B W f) :=
  (qcqsProp X).prop_limit _ fun j ↦ match j with
    | none => hB
    | some k => hW k

end WeilConjectures.Etale


