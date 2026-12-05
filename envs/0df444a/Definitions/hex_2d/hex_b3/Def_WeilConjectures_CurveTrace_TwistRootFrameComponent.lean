-- Prove2me | Definitions.hex_2d.hex_b3.Def_WeilConjectures_CurveTrace_TwistRootFrameComponent
-- name    : WeilConjectures_CurveTrace_TwistRootFrameComponent
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T03:10:48.517163+00:00
-- url     : https://prove2.me/theorems/2db30e21-b20e-59c3-b7e6-d1da8eee9827
-- title:
--   A component of the geometric frame cover and its compactification
-- statement:
--   `gff f h`: for a dominant morphism of integral schemes sending generic point to generic point, the induced map of function fields, compatible with the base field and an isomorphism for open immersions (instance). For a finite frame cover over a smooth curve over $k$ finite with $p^e$ elements: a connected component fixed by deck$\circ$Frobenius$^r$ lies over $\bar k$ compatibly with `rootBaseAut`; `frameDeckAut a`: the deck transformation of the cover.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_9d.hex_f9.Def_WeilConjectures_CurveTrace_PerfectComponentsCurves
import Definitions.hex_48.hex_7c.Def_WeilConjectures_CurveTrace_TraceCurveMixedComponentAutomorphism
import Definitions.hex_74.hex_65.Def_WeilConjectures_CurveTrace_TwistRootCurveTrace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A component of the geometric frame cover and its compactification -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve FiniteFields.Etale
open HomologicalComplex
open WeilConjectures.Etale WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.ParallelComponents
open WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism
namespace WeilConjectures.CurveTrace.Twist
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section GenericFF

/-- The map of function fields induced by a morphism preserving generic points. -/
def gff {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y)
    (h : f (genericPoint X) = genericPoint Y) : Y.functionField ⟶ X.functionField :=
  Y.presheaf.stalkSpecializes (specializes_of_eq h) ≫ f.stalkMap (genericPoint X)

theorem germ_gff {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y)
    (h : f (genericPoint X) = genericPoint Y) :
    Y.presheaf.germ ⊤ (genericPoint Y) trivial ≫ gff f h =
      f.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial := by
  unfold gff
  rw [← Category.assoc, TopCat.Presheaf.germ_stalkSpecializes, Scheme.Hom.germ_stalkMap]
  rfl

theorem gff_base {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y] {K : Type} [Field K]
    (f : X ⟶ Y) (h : f (genericPoint X) = genericPoint Y) (c : Y ⟶ Spec (.of K)) (a : K) :
    gff f h (AlgebraicCurve.baseToFunctionField c a) =
      AlgebraicCurve.baseToFunctionField (f ≫ c) a := by
  have h1 := congrArg (fun φ ↦ φ.hom (c.appTop ((Scheme.ΓSpecIso (CommRingCat.of K)).inv a)))
    (germ_gff f h)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h1
  refine h1.trans ?_
  change X.presheaf.germ ⊤ (genericPoint X) trivial _ = X.presheaf.germ ⊤ (genericPoint X) trivial _
  rw [Scheme.Hom.comp_appTop]
  rfl

/-- For an open immersion it is an isomorphism. Registered as an instance. -/
instance gff_isIso_openImmersion {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y)
    [IsOpenImmersion f] (h : f (genericPoint X) = genericPoint Y) : IsIso (gff f h) := by
  unfold gff
  have : IsIso (f.stalkMap (genericPoint X)) :=
    (IsOpenImmersion.iff_isIso_stalkMap.1 inferInstance).2 _
  have : IsIso (Y.presheaf.stalkSpecializes (specializes_of_eq h)) :=
    inferInstanceAs (IsIso (Y.presheaf.stalkCongr (Inseparable.of_eq h).symm).hom)
  infer_instance

end GenericFF

section Transport

variable {K : Type} [Field K] {k : Type} [Field k] [Algebra k K]
  {Y C : Scheme.{0}} [IsIntegral Y] [IsIntegral C] (d : C ⟶ Spec (.of K))
  (j : Y ⟶ C) [IsOpenImmersion j] (bY : Aut Y) (b : Aut C) (hopen : j ≫ b.hom = bY.hom ≫ j)

end Transport

variable {k : Type} [Field k] [Finite k] {X : Scheme.{0}}
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [QuasiCompact c] [IsSeparated c]
  {L : SmallEtaleAbelianSheaf X} {M : Type} [AddCommGroup M] [Finite M] (R : FiniteFrameCover L M)
  (p : ℕ) [Fact p.Prime] [CharP k p] (e : ℕ) (he : Nat.card k = p ^ e)
  (a : AddAut M) (r : ℕ) (hr : 0 < r)
  (s : _root_.ConnectedComponents (geom (frameStructure c R)))
  (hs : componentPermutation (frameMixedAut c R p a r) s = s)

local instance rootFrameNoetherian : IsNoetherian (geom (frameStructure c R)) :=
  geometricFrameNoetherian c R

include he in

theorem frameMixedComponent_rootBase :
    (frameMixedComponentAut c R p a r s hs).hom ≫ frameComponentStructure c R s =
      frameComponentStructure c R s ≫ (rootBaseAut (k := k) p e r).hom := by
  let g := geomToSpec (frameStructure c R)
  have hpow := semilinear_power_base g (geometricFrameFrobenius c R p)
    (descendedPointFieldIso (k := k) p e) (descendedPointFrobenius_base p (frameStructure c R) e he) r
  have hd : (geometricFrameDeck c R a).hom ≫ g = g ≫ (1 : Aut (Spec (.of (AlgebraicClosure k)))).hom := by
    change _ = g ≫ 𝟙 _
    rw [Category.comp_id]
    exact geometricFrameDeck_base c R a
  have hm := semilinear_mul_base g _ _ _ _ hpow hd
  rw [one_mul] at hm
  change (frameMixedComponentAut c R p a r s hs).hom ≫ (componentOpen s).ι ≫ g =
    ((componentOpen s).ι ≫ g) ≫ _
  rw [← Category.assoc, frameMixedComponentAut_inclusion, Category.assoc]
  change (componentOpen s).ι ≫ (frameMixedAut c R p a r).hom ≫ g = _
  rw [hm, Category.assoc]

variable (C : Scheme.{0}) [IsIntegral C] (d : C ⟶ Spec (.of (AlgebraicClosure k)))
  [IsProper d] [SmoothOfRelativeDimension 1 d]
  (j : (componentOpen s).toScheme ⟶ C) [IsOpenImmersion j]
  (hjd : j ≫ d = frameComponentStructure c R s)
  (b : Aut C) (hb : b.hom ≫ d = d ≫ (rootBaseAut (k := k) p e r).hom)
  (hopen : j ≫ b.hom = (frameMixedComponentAut c R p a r s hs).hom ≫ j)

/-- The deck transformation of the frame cover attached to a group automorphism. -/
abbrev frameDeckAut : Aut R.P.left := FrameCover.deckSchemeIso R.toRelRepr a

end WeilConjectures.CurveTrace.Twist


