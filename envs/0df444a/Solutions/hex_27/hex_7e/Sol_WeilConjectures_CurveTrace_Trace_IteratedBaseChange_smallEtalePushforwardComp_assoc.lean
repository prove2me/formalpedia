-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Trace.IteratedBaseChange.smallEtalePushforwardComp_assoc
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:08:36.475818+00:00
-- url     : https://prove2.me/submissions/0b93aad4-0bdc-4eb5-ad4b-f19e73e5f3e4

import Mathlib
import Definitions.hex_da.hex_05.Def_WeilConjectures_CurveTrace_TraceCurveNestedBaseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Trace.IteratedBaseChange.smallEtalePushforwardComp_assoc`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.PullbackCoh

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Setting

variable {U U' Ub Ub' Xb : Scheme.{0}}
  (j' : U' ⟶ U)
  [IsOpenImmersion j']
  (ι : Ub' ⟶ Ub)
  [IsOpenImmersion ι]
  (iU : Ub ⟶ Xb)
  [IsOpenImmersion iU]

end Setting

theorem proj_comp {X : Scheme.{0}} {A B C : X.Etale} (a : A ⟶ B) (b : B ⟶ C) {R : Scheme.{0}}
    {pA : A.left ⟶ R} {pB : B.left ⟶ R} {pC : C.left ⟶ R} (hb : b.left ≫ pC = pB)
    (ha : a.left ≫ pB = pA) : (a ≫ b).left ≫ pC = pA := by
  change (a.left ≫ b.left) ≫ pC = pA
  rw [Category.assoc, hb, ha]

theorem bc_proj {S T : Scheme.{0}} (π : S ⟶ T) {A B : T.Etale} (a : A ⟶ B) {R : Scheme.{0}}
    {pA : A.left ⟶ R} {pB : B.left ⟶ R} (h : a.left ≫ pB = pA) :
    ((smallEtaleBaseChange π).map a).left ≫ pullback.fst B.hom π ≫ pB =
      pullback.fst A.hom π ≫ pA := by
  have e : ((smallEtaleBaseChange π).map a).left ≫ pullback.fst B.hom π =
      pullback.fst A.hom π ≫ a.left := by
    change pullback.lift (pullback.fst A.hom π ≫ a.left) (pullback.snd A.hom π) _ ≫
      pullback.fst B.hom π = _
    exact pullback.lift_fst _ _ _
  rw [← Category.assoc, e, Category.assoc, h]

section Setting2

variable {U U' Ub Ub' Xb : Scheme.{0}}
  (j' : U' ⟶ U)
  [IsOpenImmersion j']
  (ι : Ub' ⟶ Ub)
  [IsOpenImmersion ι]
  (iU : Ub ⟶ Xb)
  [IsOpenImmersion iU]

end Setting2

section Geom

open WeilConjectures.CurveTrace.Trace

variable {κ : Type}
  [Field κ]
  [Finite κ]
  (p : ℕ)
  [Fact p.Prime]
  [CharP κ p]
  {X U U' : Scheme.{0}}
  (jX : U ⟶ X)
  [IsOpenImmersion jX]
  (j' : U' ⟶ U)
  [IsOpenImmersion j']

end Geom

section LambdaForget

open CoefficientComplex CoefficientComplex.Coefficients

variable (n : ℕ)

section PhiLambda

variable {U U' Ub Ub' Xb : Scheme.{0}}
  (j' : U' ⟶ U)
  [IsOpenImmersion j']
  (ι : Ub' ⟶ Ub)
  [IsOpenImmersion ι]
  (iU : Ub ⟶ Xb)
  [IsOpenImmersion iU]

end PhiLambda

section PhiLambdaCoh

variable {U U' Ub Ub' Xb : Scheme.{0}}
  (j' : U' ⟶ U)
  [IsOpenImmersion j']
  (ι : Ub' ⟶ Ub)
  [IsOpenImmersion ι]
  (iU : Ub ⟶ Xb)
  [IsOpenImmersion iU]

end PhiLambdaCoh

end LambdaForget

section PhiLambdaGen

open CoefficientComplex CoefficientComplex.Coefficients

variable (n : ℕ)
  {U U' Ub Ub' Xb : Scheme.{0}}
  (j' : U' ⟶ U)
  [IsOpenImmersion j']
  (ι : Ub' ⟶ Ub)
  [IsOpenImmersion ι]
  (iU : Ub ⟶ Xb)
  [IsOpenImmersion iU]

variable (iU' : Ub' ⟶ Xb)
  [IsOpenImmersion iU']

end PhiLambdaGen

section OpenSide

open WeilConjectures.CurveTrace.Trace CoefficientComplex CoefficientComplex.Coefficients

variable (n : ℕ)
  {κ : Type}
  [Field κ]
  [Finite κ]
  (p : ℕ)
  [Fact p.Prime]
  [CharP κ p]
  {X U U' : Scheme.{0}}
  (jX : U ⟶ X)
  [IsOpenImmersion jX]
  (j' : U' ⟶ U)
  [IsOpenImmersion j']

variable (L : CochainComplex (Sheaves U' n) ℤ) (m : ℤ) [L.IsStrictlyGE m]
  [CochainComplex.IsStrictlyGE (((nativeShriek j' n).mapHomologicalComplex (ComplexShape.up ℤ)).obj L) m]

end OpenSide

end WeilConjectures.CurveTrace.PullbackCoh
end

end

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.Trace.IteratedBaseChange

theorem namedAssocTransport_fst {W X Y Z : Scheme.{0}} (f : W ⟶ X) (g : X ⟶ Y)
    (l : Y ⟶ Z) (V : Z.Etale) :
    (namedAssocTransport f g l V).left ≫ pullback.fst V.hom ((f ≫ g) ≫ l) =
      pullback.fst V.hom (f ≫ g ≫ l) := by
  change (pullback.lift (pullback.fst V.hom (f ≫ g ≫ l))
    (pullback.snd V.hom (f ≫ g ≫ l)) _) ≫ _ = _
  exact pullback.lift_fst _ _ _

end WeilConjectures.CurveTrace.Trace.IteratedBaseChange
end

end

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.CurveTrace.PullbackCoh
namespace WeilConjectures.CurveTrace.Trace.IteratedBaseChange
variable {W X Y Z : Scheme.{0}} (f : W ⟶ X) (g : X ⟶ Y) (l : Y ⟶ Z) (V : Z.Etale)

theorem namedLeft_first :
    (namedAssocTransport f g l V ≫ namedSplit (f ≫ g) l V ≫
      namedSplit f g ((smallEtaleBaseChange l).obj V)).left ≫
      (pullback.fst ((smallEtaleBaseChange g).obj ((smallEtaleBaseChange l).obj V)).hom f ≫
        pullback.fst ((smallEtaleBaseChange l).obj V).hom g ≫ pullback.fst V.hom l) =
    pullback.fst V.hom (f ≫ g ≫ l) := by
  refine proj_comp _ _ ?_ (namedAssocTransport_fst f g l V)
  refine proj_comp _ _ ?_ (namedSplit_first (f ≫ g) l V)
  simpa only [Category.assoc] using congrArg (fun z => z ≫ pullback.fst V.hom l)
    (namedSplit_first f g ((smallEtaleBaseChange l).obj V))

theorem namedRight_first :
    (namedSplit f (g ≫ l) V ≫ (smallEtaleBaseChange f).map (namedSplit g l V)).left ≫
      (pullback.fst ((smallEtaleBaseChange g).obj ((smallEtaleBaseChange l).obj V)).hom f ≫
        pullback.fst ((smallEtaleBaseChange l).obj V).hom g ≫ pullback.fst V.hom l) =
    pullback.fst V.hom (f ≫ g ≫ l) := by
  refine proj_comp _ _ ?_ (namedSplit_first f (g ≫ l) V)
  exact bc_proj f (namedSplit g l V) (namedSplit_first g l V)
end WeilConjectures.CurveTrace.Trace.IteratedBaseChange
end

end

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.Trace.IteratedBaseChange
variable {W X Y Z : Scheme.{0}} (f : W ⟶ X) (g : X ⟶ Y) (l : Y ⟶ Z) (V : Z.Etale)

theorem namedSplit_assoc :
    namedAssocTransport f g l V ≫ namedSplit (f ≫ g) l V ≫
      namedSplit f g ((smallEtaleBaseChange l).obj V) =
    namedSplit f (g ≫ l) V ≫ (smallEtaleBaseChange f).map (namedSplit g l V) := by
  apply MorphismProperty.Over.Hom.ext
  apply (namedNestedPullback f g l V).hom_ext
  · exact (namedLeft_first f g l V).trans (namedRight_first f g l V).symm
  · exact (MorphismProperty.Over.w (namedAssocTransport f g l V ≫
        namedSplit (f ≫ g) l V ≫ namedSplit f g ((smallEtaleBaseChange l).obj V))).trans
      (MorphismProperty.Over.w (namedSplit f (g ≫ l) V ≫
        (smallEtaleBaseChange f).map (namedSplit g l V))).symm
end WeilConjectures.CurveTrace.Trace.IteratedBaseChange
end

end

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.Trace.IteratedBaseChange

/-- Associativity of the composition isomorphisms of pushforwards -/
theorem _root_.solution {W X Y Z : Scheme.{0}}
    (f : W ⟶ X) (g : X ⟶ Y) (l : Y ⟶ Z) :
    Functor.isoWhiskerRight (smallEtalePushforwardComp f g) (smallEtalePushforward l) ≪≫
      smallEtalePushforwardComp (f ≫ g) l ≪≫
      eqToIso (congrArg smallEtalePushforward (Category.assoc f g l)) =
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (smallEtalePushforward f) (smallEtalePushforwardComp g l) ≪≫
      smallEtalePushforwardComp f (g ≫ l) := by
  apply Iso.ext
  apply NatTrans.ext
  funext A
  apply Sheaf.hom_ext
  refine NatTrans.ext (funext fun V => ?_)
  obtain ⟨V⟩ := V
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Category.id_comp, sheafHom_comp_app,
    smallEtalePushforward_map_app, smallEtalePushforwardComp_hom_app_app, eqToIso.hom]
  have hc := smallEtalePushforward_eqToHom_app_app (Category.assoc f g l) A V
  erw [hc]
  erw [smallEtalePushforward_obj_map f A]
  have h := congrArg (fun m => A.obj.map m.op) (namedSplit_assoc f g l V)
  simp only [op_comp, CategoryTheory.Functor.map_comp, Category.assoc] at h
  exact h
end WeilConjectures.CurveTrace.Trace.IteratedBaseChange
end

end
