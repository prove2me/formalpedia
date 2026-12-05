-- Prove2me | Definitions.hex_8a.hex_1d.Def_WeilConjectures_CurveTrace_LccFrameTorsor
-- name    : WeilConjectures_CurveTrace_LccFrameTorsor
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:21:12.186506+00:00
-- url     : https://prove2.me/theorems/8a1d069a-2664-5f17-9777-1e99706a3aa6
-- title:
--   Frame covers are torsors under the automorphisms of the coefficients
-- statement:
--   Let $L$ be an abelian sheaf on $X_{ét}$ and $M$ an abelian group; a frame cover of $L$ is an étale $P$ over $U$ with a frame $z:M\to L(P)$ (a trivialization $L|_P\cong\underline M$) representing frames over $U$.
--   - `Lifts R t`: the maps to $P$ with the same image in $U$ as $t$; `twistLift R t g`: the lift whose frame is that of $t$ twisted by a locally constant $g$ with values in $\operatorname{Aut}M$.
--   - `FiniteFrameCover L M`: a frame cover of $L$ over $X$ surjective onto $X$; its projection is finite étale and `trivialization R`: $L|_P\cong\underline M$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.4 (tag 03RV): finite locally constant sheaves are represented by finite étale morphisms, p. 101. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1a.hex_47.Def_WeilConjectures_CurveTrace_LccCover
import Definitions.hex_56.hex_d4.Def_WeilConjectures_CurveTrace_LccGaloisAction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Frame covers are torsors under the automorphisms of the coefficients -/

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.TraceFormula.Finiteness
open WeilConjectures.Etale
open WeilConjectures.Etale.Torsor
open WeilConjectures.Etale.LocConstU

namespace WeilConjectures.CurveTrace.FrameCover

universe u
variable {X : Scheme.{u}} {L : SmallEtaleAbelianSheaf X}
  {M : Type u} [AddCommGroup M] [Finite M] {U : X.Etale}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (R : RelRepr L M U) {W : X.Etale} (t : W ⟶ R.P)

/-- Maps to the frame cover with the same image in the base. -/
abbrev Lifts := {s : W ⟶ R.P // s ≫ R.π = t ≫ R.π}

/-- The lift whose frame is twisted by a locally constant automorphism. -/
def twistLift (g : LocallyConstant W.left (AddAut M)) : Lifts R t :=
  ⟨(R.surj (t ≫ R.π) (frSmul (frRes R.z t) g) ((R.frame.restrict t).smul g)).choose,
    (R.surj (t ≫ R.π) (frSmul (frRes R.z t) g) ((R.frame.restrict t).smul g)).choose_spec.1⟩

omit [Finite M] in
@[simp] theorem twistLift_frame (g : LocallyConstant W.left (AddAut M)) :
    frRes R.z (twistLift R t g).val = frSmul (frRes R.z t) g :=
  (R.surj (t ≫ R.π) (frSmul (frRes R.z t) g) ((R.frame.restrict t).smul g)).choose_spec.2

end FrameCover

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A frame cover of a sheaf over the whole scheme, surjective onto it. -/
structure FiniteFrameCover {X : Scheme.{0}} (L : SmallEtaleAbelianSheaf X)
    (M : Type) [AddCommGroup M] extends RelRepr L M (topEtale X) where
  surjective : Surjective P.hom

namespace FiniteFrameCover

variable {X : Scheme.{0}} {L : SmallEtaleAbelianSheaf X}
  {M : Type} [AddCommGroup M]

theorem finite_projection (R : FiniteFrameCover L M) : IsFinite R.P.hom := by
  have h := MorphismProperty.Over.w R.π
  change R.π.left ≫ 𝟙 X = R.P.hom at h
  have e : R.π.left = R.P.hom := (Category.comp_id R.π.left).symm.trans h
  exact e ▸ R.toRelRepr.finite

theorem etale (R : FiniteFrameCover L M) : AlgebraicGeometry.Etale R.P.hom := R.P.prop

/-- The trivialization of the sheaf on a finite frame cover. -/
def trivialization (R : FiniteFrameCover L M) :
    (smallEtalePullback R.P.hom).obj L ≅ cst R.P.left (abOf M) :=
  pullbackIso_of_frame (Iso.refl (abOf M)) R.z R.frame

variable [Finite M]

end FiniteFrameCover

end WeilConjectures.CurveTrace


