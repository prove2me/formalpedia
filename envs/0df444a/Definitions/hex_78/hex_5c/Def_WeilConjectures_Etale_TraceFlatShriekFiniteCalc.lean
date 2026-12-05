-- Prove2me | Definitions.hex_78.hex_5c.Def_WeilConjectures_Etale_TraceFlatShriekFiniteCalc
-- name    : WeilConjectures_Etale_TraceFlatShriekFiniteCalc
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T05:18:45.422464+00:00
-- url     : https://prove2.me/theorems/785c6476-e918-5f51-bf7b-d9fd700f00b2
-- title:
--   The graph square for extension by zero followed by a finite map
-- statement:
--   Let $a:V\to C$ be étale, $f:C\to X$ finite with $a\circ f$ étale (universe $0$); write $P=V\times_XC$ (along $f\circ a$ and $f$) with projections $p:P\to V$, $b:P\to C$, and $d:V\to P$ the graph of $a$ (open and closed). Then $P$ is cartesian over $f$ and $f\circ a$ (`finiteShriekSquare`). For a geometric point $u$ of $V$, `sectionGraphPoint u d p hd` is the fibre point $d\circ u$ of $p$; for an open immersion $a$, `shriekCompLift` sends fibre points of $f\circ a$ to fibre points of $f$, injectively, with image the points lying in $a(V)$.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_bf.hex_91.Def_WeilConjectures_Etale_TraceFlatShriekFiniteMap
import Definitions.hex_bf.hex_55.Def_WeilConjectures_Etale_TraceFlatShriekStalkRestrPullback
import Definitions.hex_d3.hex_78.Def_WeilConjectures_Etale_TraceFlatStalkComp
import Definitions.hex_92.hex_f3.Def_WeilConjectures_Etale_TraceFlatSupportStalk

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The graph square for extension by zero followed by a finite map -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat

section Square

variable {P V C X : Scheme.{0}} {b : P ⟶ C} {p : P ⟶ V} {f : C ⟶ X}
  {g : V ⟶ X} (h : IsPullback b p f g) [IsFinite f]
  {K : Type} [Field K] [IsAlgClosed K] (u : Spec (.of K) ⟶ V)

end Square

end WeilConjectures.Etale.TraceFlat

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat

private lemma cancel_unit_tail {D : Type*} [Category D]
    {S T U W Z : D} (η : S ⟶ T) (r : T ⟶ U) (x : U ⟶ W) (E : Z ≅ W) :
    (η ≫ r ≫ x ≫ E.inv ≫ 𝟙 Z) ≫ E.hom = (η ≫ r) ≫ x := by
  simp [Category.assoc]

variable {V C X : Scheme.{0}} (a : V ⟶ C) [Etale a] (f : C ⟶ X) [IsFinite f]
  [Etale (a ≫ f)] {K : Type} [Field K] [IsAlgClosed K] (u : Spec (.of K) ⟶ V)

local notation "p" => finiteShriekGraphLeft a f
local notation "b" => finiteShriekGraphRight a f
local notation "d" => finiteShriekGraph a f
local notation "s" => u ≫ (a ≫ f)

omit [Etale a] [IsFinite f] [Etale (a ≫ f)] in
theorem finiteShriekSquare : IsPullback b p f (a ≫ f) :=
  (IsPullback.of_hasPullback (a ≫ f) f).flip

end WeilConjectures.Etale.TraceFlat

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.TraceFlat

variable {V : Scheme.{0}} {K : Type} [Field K] [IsAlgClosed K] (u : Spec (.of K) ⟶ V)

section Section

variable {P : Scheme.{0}} (d : V ⟶ P) [IsOpenImmersion d] [IsClosedImmersion d]
  (p : P ⟶ V) (hd : d ≫ p = 𝟙 V)

/-- The fibre point of `p` given by the section `d` at a geometric point. -/
def sectionGraphPoint : FibPt p u :=
  ⟨u ≫ d, (Category.assoc _ _ _).trans (by rw [hd, Category.comp_id])⟩

end Section
end WeilConjectures.Etale.TraceFlat

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat

variable {V P C : Scheme.{0}} (d : V ⟶ P) [IsOpenImmersion d] [IsClosedImmersion d]
  (p : P ⟶ V) (b : P ⟶ C) (a : V ⟶ C) (hd : d ≫ p = 𝟙 V) (ha : d ≫ b = a)
  {K : Type} [Field K] [IsAlgClosed K] (u : Spec (.of K) ⟶ V)

end WeilConjectures.Etale.TraceFlat

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat

variable {V C X : Scheme.{0}} (a : V ⟶ C) [IsOpenImmersion a] (f : C ⟶ X) [IsFinite f]
  [Etale (a ≫ f)] {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ X)

/-- Fibre points of `a ≫ f` as fibre points of `f`. -/
def shriekCompLift (w : FibPt (a ≫ f) s) : FibPt f s :=
  ⟨w.val ≫ a, (Category.assoc _ _ _).trans w.property⟩

lemma shriekCompLift_injective : Function.Injective (shriekCompLift a f s) := by
  intro t w h
  exact Subtype.ext ((cancel_mono a).mp (congrArg Subtype.val h))

lemma shriekCompLift_range (t : FibPt f s) (h : t.val default ∈ Set.range a) :
    ∃ w : FibPt (a ≫ f) s, shriekCompLift a f s w = t := by
  have hr : Set.range t.val ⊆ Set.range a := by
    rintro _ ⟨v, rfl⟩
    rw [Subsingleton.elim v default]
    exact h
  let u := IsOpenImmersion.lift a t.val hr
  have hu : u ≫ a = t.val := IsOpenImmersion.lift_fac _ _ _
  exact ⟨⟨u, (Category.assoc _ _ _).symm.trans
    ((congrArg (fun m ↦ m ≫ f) hu).trans t.property)⟩, Subtype.ext hu⟩

variable (u : Spec (.of K) ⟶ V)
local notation "p" => finiteShriekGraphLeft a f
local notation "d" => finiteShriekGraph a f
local notation "h" => finiteShriekSquare a f

lemma fibPtEquiv_sectionGraphPoint :
    fibPtEquiv h u (sectionGraphPoint u d p (finiteShriekGraph_left a f)) =
      shriekCompLift a f (u ≫ (a ≫ f)) ⟨u, rfl⟩ :=
  Subtype.ext ((Category.assoc _ _ _).trans
    (congrArg (fun m ↦ u ≫ m) (finiteShriekGraph_right a f)))

end WeilConjectures.Etale.TraceFlat

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat

private lemma entry_calculation {D A : Type*} [Category D] [Category A] (F : D ⥤ A)
    {Y₀ Y₁ Y₂ Y₃ : D} (η : Y₀ ⟶ Y₁) (β : Y₁ ⟶ Y₂) (y : Y₀ ⟶ Y₃) (x : Y₃ ⟶ Y₂)
    {S T U W : A} (e : F.obj Y₀ ⟶ S) (g : S ⟶ T) (α : T ⟶ F.obj Y₁)
    (v : T ⟶ U) (ρ : U ⟶ W) (m : F.obj Y₂ ⟶ W)
    (h₁ : e ≫ g ≫ α = F.map η) (h₂ : η ≫ β = y ≫ x)
    (h₃ : α ≫ F.map β ≫ m = v ≫ ρ) :
    (e ≫ g ≫ v) ≫ ρ = F.map y ≫ (F.map x ≫ m) := by
  simp only [Category.assoc]
  rw [← h₃, ← Category.assoc g, ← Category.assoc e, h₁,
    ← Functor.map_comp_assoc, h₂, Functor.map_comp, Category.assoc]

variable {V C X : Scheme.{0}} (a : V ⟶ C) [Etale a] (f : C ⟶ X) [IsFinite f]
  [Etale (a ≫ f)] {K : Type} [Field K] [IsAlgClosed K] (u : Spec (.of K) ⟶ V)


end WeilConjectures.Etale.TraceFlat


