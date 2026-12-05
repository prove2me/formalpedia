-- Prove2me | Definitions.hex_b2.hex_51.Def_WeilConjectures_CurveTrace_PerfectPointOpenClosedPartition
-- name    : WeilConjectures_CurveTrace_PerfectPointOpenClosedPartition
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T21:02:32.716151+00:00
-- url     : https://prove2.me/theorems/b251ff7c-bba3-5f1d-a8ce-788d5d847507
-- title:
--   Rational points split between an open and its closed complement
-- statement:
--   For $c:X\to\operatorname{Spec}K$ and a closed immersion $i$ with open complement $j$: `openClosedFibPointMap`, `openClosedFibPointEquiv`: $K$-points of $X$ are the disjoint union of those of the complement and of $Z$.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_70.hex_cd.Def_WeilConjectures_CurveTrace_PerfectClosedPointLift
import Definitions.hex_38.hex_22.Def_WeilConjectures_Etale_FinitePointCover

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Rational points split between an open and its closed complement -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] {X Z : Scheme.{0}}
  (c : X ⟶ Spec (.of K)) (i : Z ⟶ X) [IsClosedImmersion i]

/-- Points of the open complement and of the closed subscheme as points of the scheme. -/
def openClosedFibPointMap :
    FibPt (jCompl i ≫ c) (𝟙 (Spec (.of K))) ⊕ FibPt (i ≫ c) (𝟙 (Spec (.of K))) →
      FibPt c (𝟙 (Spec (.of K)))
  | .inl u => ⟨u.val ≫ jCompl i, by rw [Category.assoc]; exact u.property⟩
  | .inr z => ⟨z.val ≫ i, by rw [Category.assoc]; exact z.property⟩

 theorem openClosedFibPointMap_disjoint
    (u : FibPt (jCompl i ≫ c) (𝟙 (Spec (.of K))))
    (z : FibPt (i ≫ c) (𝟙 (Spec (.of K)))) :
    openClosedFibPointMap c i (.inl u) ≠ openClosedFibPointMap c i (.inr z) := by
  intro h
  have h' := congrArg (fun t : FibPt c (𝟙 (Spec (.of K))) => t.val default) h
  have ho : (jCompl i) (u.val default) ∉ Set.range i := by
    change (u.val default).val ∉ Set.range i
    exact (u.val default).property
  exact ho ⟨z.val default, h'.symm⟩

 theorem openClosedFibPointMap_injective : Function.Injective (openClosedFibPointMap c i) := by
  intro a b h
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      congr 1
      apply Subtype.ext
      apply (cancel_mono (jCompl i)).1
      exact congrArg Subtype.val h
    | inr b => exact False.elim (openClosedFibPointMap_disjoint c i a b h)
  | inr a =>
    cases b with
    | inl b => exact False.elim (openClosedFibPointMap_disjoint c i b a h.symm)
    | inr b =>
      congr 1
      apply Subtype.ext
      apply (cancel_mono i).1
      exact congrArg Subtype.val h

 theorem openClosedFibPointMap_surjective : Function.Surjective (openClosedFibPointMap c i) := by
  intro t
  by_cases ht : t.val default ∈ Set.range i
  · obtain ⟨z, hz⟩ := exists_closedPoint_lift i t.val ht
    refine ⟨.inr ⟨z, ?_⟩, Subtype.ext hz⟩
    rw [← Category.assoc, hz, t.property]
  · have hr : Set.range t.val ⊆ Set.range (jCompl i) := by
      rintro _ ⟨x, rfl⟩
      rw [Scheme.Opens.range_ι]
      change t.val x ∉ Set.range i
      simpa only [Subsingleton.elim x default] using ht
    let u := IsOpenImmersion.lift (jCompl i) t.val hr
    have hu : u ≫ jCompl i = t.val := IsOpenImmersion.lift_fac _ _ _
    refine ⟨.inl ⟨u, ?_⟩, Subtype.ext hu⟩
    rw [← Category.assoc, hu, t.property]

/-- Points of a scheme split between an open and its closed complement. -/
def openClosedFibPointEquiv :
    FibPt (jCompl i ≫ c) (𝟙 (Spec (.of K))) ⊕ FibPt (i ≫ c) (𝟙 (Spec (.of K))) ≃
      FibPt c (𝟙 (Spec (.of K))) :=
  Equiv.ofBijective (openClosedFibPointMap c i)
    ⟨openClosedFibPointMap_injective c i, openClosedFibPointMap_surjective c i⟩

end WeilConjectures.CurveTrace


