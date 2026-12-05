-- Prove2me | Definitions.hex_54.hex_9a.Def_WeilConjectures_CurveTrace_PerfectFrameFibreCoordinates
-- name    : WeilConjectures_CurveTrace_PerfectFrameFibreCoordinates
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T22:53:50.334736+00:00
-- url     : https://prove2.me/theorems/549a6483-f906-570f-a387-fe875ddb8403
-- title:
--   Geometric points of a frame cover form an $\operatorname{Aut}M$-torsor
-- statement:
--   Let $R$ be a finite frame cover of an abelian sheaf $L$ on $X_{ét}$ with finite coefficients $M$ (a finite étale surjective $P\to X$ with a trivialization $L|_P\cong\underline M$), and $\operatorname{Aut}M$ acting on $P$ by deck transformations. For a geometric point $s$ of $X$ and a lift $t$: `relativeEquiv` identifies fibre points of $\pi$ and of $P\to X$; `pointEquiv R s t`: $\operatorname{Aut}M\cong$ fibre points over $s$, $g\mapsto t\circ\mathrm{deck}(g)$, compatible with the action; `reindex`: functions on fibre points as functions on $\operatorname{Aut}M$.
-- source:
--   Stacks Project, chapter The Trace Formula (chapter PDF compiled 2026-07-14), Theorem 16.1 (tag 03UG), proof, Steps 3 to 7: Galois covering trivializing a finite locally constant sheaf, modules over $\Lambda[G]$ and perfect complexes, p. 20. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_61.hex_85.Def_WeilConjectures_CurveTrace_PerfectFrameCompactComplex
import Definitions.hex_b6.hex_40.Def_WeilConjectures_CurveTrace_PerfectFrameTorsorFibres
import Definitions.hex_d7.hex_d4.Def_WeilConjectures_CurveTrace_PerfectRegularFibres

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Geometric points of a frame cover form an $\operatorname{Aut}M$-torsor -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.TraceFormula.Finiteness
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.FrameFibre

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} {L : SmallEtaleAbelianSheaf X}
  {M : Type} [AddCommGroup M] [Finite M] (R : FiniteFrameCover L M)

omit [Finite M] in
theorem projection_eq : R.π.left = R.P.hom := by
  have h := MorphismProperty.Over.w R.π
  change R.π.left ≫ 𝟙 X = R.P.hom at h
  exact (Category.comp_id R.π.left).symm.trans h

variable {Ω : Type} [Field Ω] (s : Spec (.of Ω) ⟶ X) (t : FibPt R.P.hom s)

/-- Fibre points of the projection identified with fibre points over the base. -/
def relativeEquiv : FibPt R.π.left (t.val ≫ R.π.left) ≃ FibPt R.P.hom s where
  toFun u := ⟨u.val, by simpa only [projection_eq, t.property] using u.property⟩
  invFun u := ⟨u.val, by simpa only [projection_eq, t.property] using u.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The automorphisms of the coefficients identified with the fibre points over `s`. -/
def pointEquiv : FrameCover.Group M ≃ FibPt R.P.hom s :=
  (show FrameCover.Group M ≃ AddAut M from Equiv.refl _).trans
    ((FrameCover.Split.fibreEquiv R.toRelRepr t.val).trans (relativeEquiv R s t))

@[simp] theorem pointEquiv_val (g : FrameCover.Group M) :
    (pointEquiv R s t g).val = t.val ≫ (FrameCover.deck R.toRelRepr g.toAdd).left := rfl

theorem pointEquiv_post (g h : FrameCover.Group M) :
    GaloisPush.postDeck R.P s (FrameCover.deckIso R.toRelRepr g.toAdd) (pointEquiv R s t h) =
      pointEquiv R s t (h * g) := by
  apply Subtype.ext
  exact (FrameCover.Split.fibreMap_add R.toRelRepr t.val h.toAdd g.toAdd).symm

variable [IsAlgClosed Ω] (A : Ab.{1})

local instance perfectFrameFibreCoordinatesIsFinite : IsFinite R.P.hom := R.finite_projection

/-- Functions on fibre points reindexed by the automorphism group. -/
def reindex : (FibPt R.P.hom s → A) ≃+ (FrameCover.Group M → A) where
  toFun f g := f (pointEquiv R s t g)
  invFun f u := f ((pointEquiv R s t).symm u)
  left_inv f := by funext u; simp
  right_inv f := by funext g; simp
  map_add' _ _ := rfl

end WeilConjectures.CurveTrace.FrameFibre


