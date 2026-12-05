-- Prove2me | Definitions.hex_2b.hex_ac.Def_WeilConjectures_CurveTrace_PerfectGodementQuotient
-- name    : WeilConjectures_CurveTrace_PerfectGodementQuotient
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T10:04:18.330154+00:00
-- url     : https://prove2.me/theorems/2bac798d-5b6a-5490-abad-d31e1326660a
-- title:
--   The Godement quotient and its iterates
-- statement:
--   `quotient X`: the cokernel of $F\to$ (Godement step of $F$), additive (instance); `quotientProjection`; `quotientIter X q`: its $q$-th iterate, additive (instance). When $F$ is killed by $n$ with a $G$-action whose stalks are injective $\mathbb Z/n[G]$-modules, the stalks and sections of the iterated quotients and steps remain injective.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 4.2.1, Définition 4.2.2 and Proposition 4.2.3: Godement (canonical flasque) resolution relative to a conservative family of points, exact in the sheaf, with terms $k_*k^*$ and canonically split stalks, pp. 211-212 of the PDF. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Ergebnisse 3. Folge 13, Springer, 1988, Chapter I, §12, proof of Theorem 12.15: the canonical Godement resolution, exact, flabby, injective when the stalks are injective, p. 129 (PDF p. 145). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c5.hex_2d.Def_WeilConjectures_CurveTrace_ActionModulesExact
import Definitions.hex_49.hex_d3.Def_WeilConjectures_CurveTrace_PerfectGodementSectionInjective

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The Godement quotient and its iterates -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Godement

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (X : Scheme.{0})

/-- The cokernel of the Godement unit. -/
def quotient : SmallEtaleAbelianSheaf X ⥤ SmallEtaleAbelianSheaf X where
  obj F := cokernel ((unit X).app F)
  map {F H} f := cokernel.map _ _ f ((step X).map f) ((unit X).naturality f).symm
  map_id F := by
    apply (cancel_epi (cokernel.π ((unit X).app F))).1
    simp
  map_comp f g := by
    apply (cancel_epi (cokernel.π ((unit X).app _))).1
    simp

/-- The Godement quotient is additive. Registered as an instance. -/
instance instAdditiveSmallEtaleAbelianSheafQuotient : (quotient X).Additive where
  map_add := by
    intro F H f g
    apply (cancel_epi (cokernel.π ((unit X).app F))).1
    simp [quotient, Preadditive.comp_add, Preadditive.add_comp]

/-- The projection from the Godement step to the quotient. -/
def quotientProjection : step X ⟶ quotient X where
  app F := cokernel.π ((unit X).app F)
  naturality F H f := by simp [quotient]

/-- The iterated Godement quotient. -/
def quotientIter : ℕ → SmallEtaleAbelianSheaf X ⥤ SmallEtaleAbelianSheaf X
  | 0 => 𝟭 _
  | q + 1 => quotientIter q ⋙ quotient X

/-- Iterated Godement quotients are additive. Registered as an instance. -/
instance quotientIter_additive (q : ℕ) : (quotientIter X q).Additive := by
  induction q with
  | zero => exact inferInstanceAs (𝟭 (SmallEtaleAbelianSheaf X)).Additive
  | succ q ih => exact inferInstanceAs (quotientIter X q ⋙ quotient X).Additive

variable (n : ℕ) (F : SmallEtaleAbelianSheaf X) (hF : n • 𝟙 F = 0)
  {G : Type} [Monoid G] [Finite (MonoidAlgebra (ZMod n) G)] (ρ : G →* End F)

theorem quotient_fibre_injective (y : X)
    (hi : ∀ x, Injective (TorsionActions.throughModule (sf (point X x)) n F hF ρ)) :
    Injective (TorsionActions.throughModule (quotient X ⋙ sf (point X y)) n F hF ρ) := by
  let H := sf (point X y)
  let S := (ShortComplex.mk ((unit X).app F) (cokernel.π ((unit X).app F))
    (cokernel.condition _)).map H
  have hs : S.ShortExact := (shortExact X F).map H
  let h₁ := TorsionActions.throughKilled H n F hF
  let h₂ := TorsionActions.throughKilled (step X ⋙ H) n F hF
  let h₃ := TorsionActions.throughKilled (quotient X ⋙ H) n F hF
  let ρ₁ := TorsionActions.throughAction H F ρ
  let ρ₂ := TorsionActions.throughAction (step X ⋙ H) F ρ
  let ρ₃ := TorsionActions.throughAction (quotient X ⋙ H) F ρ
  have hf (g : G) : S.f ≫ ρ₂ g = ρ₁ g ≫ S.f := by
    change H.map ((unit X).app F) ≫ H.map ((step X).map (ρ g)) =
      H.map (ρ g) ≫ H.map ((unit X).app F)
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg H.map ((unit X).naturality (ρ g)).symm
  have hg (g : G) : S.g ≫ ρ₃ g = ρ₂ g ≫ S.g := by
    change H.map ((quotientProjection X).app F) ≫ H.map ((quotient X).map (ρ g)) =
      H.map ((step X).map (ρ g)) ≫ H.map ((quotientProjection X).app F)
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg H.map ((quotientProjection X).naturality (ρ g)).symm
  exact TorsionActions.injective_third_of_shortExact n S h₁ h₂ h₃ ρ₁ ρ₂ ρ₃ hf hg hs
    (hi y) (step_fibre_injective X n F hF ρ y hi)

theorem quotientIter_fibre_injective (q : ℕ) (y : X)
    (hi : ∀ x, Injective (TorsionActions.throughModule (sf (point X x)) n F hF ρ)) :
    Injective (TorsionActions.throughModule (quotientIter X q ⋙ sf (point X y)) n F hF ρ) := by
  induction q generalizing y with
  | zero => simpa only [quotientIter, Functor.id_comp] using hi y
  | succ q ih =>
    have hi' (x : X) := Injective.of_iso
      (TorsionActions.compositionIso (quotientIter X q) (sf (point X x)) n F hF ρ) (ih x)
    have h := quotient_fibre_injective X n ((quotientIter X q).obj F)
      (TorsionActions.mapKilled (quotientIter X q) n F hF)
      (TorsionActions.mappedAction (quotientIter X q) F ρ) y hi'
    have h' := Injective.of_iso
      (TorsionActions.compositionIso (quotientIter X q) (quotient X ⋙ sf (point X y))
        n F hF ρ).symm h
    have h'' := Injective.of_iso
      (TorsionActions.throughIso _ _ n F hF ρ
        (Functor.associator (quotientIter X q) (quotient X) (sf (point X y)))).symm h'
    simpa only [quotientIter] using h''

theorem iteratedStep_section_injective (q : ℕ) (V : X.Etaleᵒᵖ)
    (hi : ∀ x, Injective (TorsionActions.throughModule (sf (point X x)) n F hF ρ)) :
    Injective (TorsionActions.throughModule
      (quotientIter X q ⋙ step X ⋙ sectionFunctor X V) n F hF ρ) := by
  apply Injective.of_iso
    (TorsionActions.compositionIso (quotientIter X q) (step X ⋙ sectionFunctor X V) n F hF ρ).symm
  exact step_section_injective X n ((quotientIter X q).obj F)
    (TorsionActions.mapKilled (quotientIter X q) n F hF)
    (TorsionActions.mappedAction (quotientIter X q) F ρ) V
    (fun x => Injective.of_iso
      (TorsionActions.compositionIso (quotientIter X q) (sf (point X x)) n F hF ρ)
      (quotientIter_fibre_injective X n F hF ρ q x hi))

end WeilConjectures.CurveTrace.Godement


