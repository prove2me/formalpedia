-- Prove2me | Definitions.hex_fa.hex_f9.Def_WeilConjectures_PoincareDuality_TraceFKRefinementSupportIso
-- name    : WeilConjectures_PoincareDuality_TraceFKRefinementSupportIso
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:31:07.71159+00:00
-- url     : https://prove2.me/theorems/faf9079e-2fa9-5c1a-aa8f-91db8fbda358
-- title:
--   Supports along a refinement: setup
-- statement:
--   Preliminaries for the support isomorphism along a refinement.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_51.hex_93.Def_WeilConjectures_Etale_CurveH1System
import Definitions.hex_cd.hex_8b.Def_WeilConjectures_Etale_FiniteCohomology
import Definitions.hex_b4.hex_bc.Def_WeilConjectures_PoincareDuality_TraceFKRefinementSupportMap

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Supports along a refinement: setup -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat

namespace WeilConjectures.PoincareDuality.TraceFK

private theorem bijective_family_of_coordinates {A I : Type*} {D : I → Type*} (a : A)
    (f : A → ∀ i, D i) (h : ∀ i, Function.Bijective (fun x ↦ f x i))
    (hc : (Nonempty I ∧ Subsingleton I) ∨ Subsingleton A) :
    Function.Bijective f := by
  rcases hc with ⟨⟨i⟩, hi⟩ | ha
  · refine ⟨fun x y e ↦ (h i).1 (congrFun e i), fun v ↦ ?_⟩
    obtain ⟨x, hx⟩ := (h i).2 (v i)
    refine ⟨x, funext fun j ↦ ?_⟩
    rw [hi.elim j i]
    exact hx
  · refine ⟨fun x y _ ↦ ha.elim x y, fun v ↦ ⟨a, funext fun i ↦ ?_⟩⟩
    obtain ⟨x, hx⟩ := (h i).2 (v i)
    exact (congrArg (fun z ↦ f z i) (ha.elim a x)).trans hx

variable {U P Q : Scheme.{0}} (j : U ⟶ P) (j' : U ⟶ Q)
  [IsOpenImmersion j] [IsOpenImmersion j'] {r : P ⟶ Q}
  (h : IsPullback (𝟙 U) j j' r)

set_option backward.isDefEq.respectTransparency.types false in
omit [IsOpenImmersion j] in
include h in
private theorem refinement_fibre_unique {K : Type} [Field K] (s : Spec (.of K) ⟶ Q)
    (hs : s default ∈ Set.range j') : Nonempty (FibPt r s) ∧ Subsingleton (FibPt r s) := by
  have hsub : Set.range s ⊆ Set.range j' := by
    rintro _ ⟨x, rfl⟩
    rw [Subsingleton.elim x default]
    exact hs
  let u := IsOpenImmersion.lift j' s hsub
  have hu : u ≫ j' = s := IsOpenImmersion.lift_fac _ _ _
  have hcomp : (u ≫ j) ≫ r = s := by
    rw [Category.assoc, ← h.w, Category.id_comp, hu]
  let t₀ : FibPt r s := ⟨u ≫ j, hcomp⟩
  have he (t : FibPt r s) : t = t₀ := by
    let e := h.lift u t.val (hu.trans t.property.symm)
    have he₁ : e ≫ 𝟙 U = u := h.lift_fst _ _ _
    have he₂ : e ≫ j = t.val := h.lift_snd _ _ _
    have he₀ : e = u := (Category.comp_id _).symm.trans he₁
    exact Subtype.ext (he₂.symm.trans (congrArg (· ≫ j) he₀))
  exact ⟨⟨t₀⟩, ⟨fun x y ↦ (he x).trans (he y).symm⟩⟩

variable [IsFinite r] (F : SmallEtaleAbelianSheaf U)

end WeilConjectures.PoincareDuality.TraceFK


