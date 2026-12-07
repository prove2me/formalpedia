-- Prove2me | Definitions.hex_9e.hex_ee.Def_WeilConjectures_CurveTrace_PerfectRegularFibresHeavy
-- name    : WeilConjectures_CurveTrace_PerfectRegularFibresHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T22:38:49.604205+00:00
-- url     : https://prove2.me/theorems/9eeebe92-4eb4-59f5-85cc-d3dd9408b90a
-- title:
--   Stalks of the regular sheaf as functions on the fibre
-- statement:
--   `regularFibreEquiv P s A`: for $P\to X$ finite étale, the stalk at $s$ of $\pi_*$ of locally constant $A$-valued functions is the group of functions on the fibre points over $s$, with germs evaluated at the lifts and automorphisms acting by translation. This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 55.2 (tag 03QP): for $f$ finite, $(f_*F)_{\bar y}=\bigoplus_{f(\bar x)=\bar y}F_{\bar x}$ and $R^qf_*F=0$ for $q\ge1$, p. 83. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d5.hex_f9.Def_WeilConjectures_Etale_FinitePushforwardStalkHeavy2
import Definitions.hex_d7.hex_d4.Def_WeilConjectures_CurveTrace_PerfectRegularFibres

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Stalks of the regular sheaf as functions on the fibre -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.LocConstU

namespace WeilConjectures.CurveTrace.GaloisPush

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} (P : X.Etale) [IsFinite P.hom]
  {Ω : Type} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ X) (A : Ab.{1})

/-- The stalk of the regular sheaf as functions on the fibre. -/
def regularFibreEquiv :
    ((Scheme.pointSmallEtale s).sheafFiber (A := Ab.{1})).obj (regularSheaf P A) ≃+
      (FibPt P.hom s → A) :=
  (WeilConjectures.Etale.stalkEquiv (f := P.hom) (s := s) (LC A)).trans
    (AddEquiv.piCongrRight fun t => (LocallyConstantFibres.fibreIso t.val A).addCommGroupIsoToAddEquiv)

theorem regularFibreEquiv_germ (V : X.Etale)
    (x : (Scheme.pointSmallEtale s).fiber.obj V)
    (f : LocallyConstant (pullback V.hom P.hom : Scheme) A) (t : FibPt P.hom s) :
    regularFibreEquiv P s A
        ((Scheme.pointSmallEtale s).toPresheafFiber V x (regularSheaf P A).obj f) t =
      f ((fibLift P.hom s x.left (Over.w x) t) (default : Spec (.of Ω))) := by
  change (LocallyConstantFibres.fibreIso t.val A).hom
    ((stalkMap P.hom s (LC A) t)
      ((Scheme.pointSmallEtale s).toPresheafFiber V x (regularSheaf P A).obj f)) = _
  have h := congrArg
    (fun k : (regularSheaf P A).obj.obj (op V) ⟶
        (Scheme.pointSmallEtale t.val).sheafFiber.obj (LC A) => k.hom f)
    (toPresheafFiber_stalkMap P.hom s (LC A) t V x)
  change (stalkMap P.hom s (LC A) t)
      ((Scheme.pointSmallEtale s).toPresheafFiber V x (regularSheaf P A).obj f) = _ at h
  rw [h]
  exact LocallyConstantFibres.fibreIso_germ t.val A ((smallEtaleBaseChange P.hom).obj V)
    (liftPt P.hom s t x) f

theorem regularFibreEquiv_action (g : Aut P)
    (a : ((Scheme.pointSmallEtale s).sheafFiber (A := Ab.{1})).obj (regularSheaf P A))
    (t : FibPt P.hom s) :
    regularFibreEquiv P s A
      ((Scheme.pointSmallEtale s).sheafFiber.map (action P A (MulOpposite.op g)) a) t =
        regularFibreEquiv P s A a (postDeck P s g t) := by
  let Φ := Scheme.pointSmallEtale s
  obtain ⟨V, x, f, rfl⟩ := Φ.toPresheafFiber_jointly_surjective a
  change LocallyConstant (pullback V.hom P.hom : Scheme) A at f
  have h := congrArg
    (fun k : (regularSheaf P A).obj.obj (op V) ⟶
        Φ.sheafFiber.obj (regularSheaf P A) => k.hom f)
    (Φ.toPresheafFiber_naturality (action P A (MulOpposite.op g)).hom V x)
  change Φ.sheafFiber.map (action P A (MulOpposite.op g))
      (Φ.toPresheafFiber V x (regularSheaf P A).obj f) =
    Φ.toPresheafFiber V x (regularSheaf P A).obj
      ((action P A (MulOpposite.op g)).hom.app (op V) f) at h
  change regularFibreEquiv P s A
      (Φ.sheafFiber.map (action P A (MulOpposite.op g))
        (Φ.toPresheafFiber V x (regularSheaf P A).obj f)) t =
    regularFibreEquiv P s A
      (Φ.toPresheafFiber V x (regularSheaf P A).obj f) (postDeck P s g t)
  rw [h, regularFibreEquiv_germ, regularFibreEquiv_germ]
  change f (deckBaseChange P g V
      ((fibLift P.hom s x.left (Over.w x) t) (default : Spec (.of Ω)))) =
    f ((fibLift P.hom s x.left (Over.w x) (postDeck P s g t)) (default : Spec (.of Ω)))
  exact congrArg f (congrArg
    (fun k : Spec (.of Ω) ⟶ pullback V.hom P.hom => k (default : Spec (.of Ω)))
    (fibLift_deck P s g t V x))

end WeilConjectures.CurveTrace.GaloisPush


