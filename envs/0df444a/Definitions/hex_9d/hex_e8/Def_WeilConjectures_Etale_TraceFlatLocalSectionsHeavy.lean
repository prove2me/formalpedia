-- Prove2me | Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
-- name    : WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:29:01.178869+00:00
-- url     : https://prove2.me/theorems/9de84c2f-a994-5053-903d-bf29e669cd1d
-- title:
--   Stalk components of unit images, and local representatives
-- statement:
--   Let $f:X\to Y$ be a finite morphism of schemes (universe $0$), $s$ a geometric point with algebraically closed field and $t$ a fibre point. The component at $t$ of the germ of the unit image of $b$ is the germ of $b$ (`component_germ_unit`); if a germ of $b$ equals the component at $t$ of a germ of $a\in(f_*f^{*}F)(U)$, then $a$ and the unit image of $b$ agree on some étale neighbourhood of the lift of $t$ (`exists_component_unit_refinement`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_fc.hex_01.Thm_WeilConjectures_Etale_TraceFlat_unit_traceComponent
import Definitions.hex_37.hex_8a.Def_WeilConjectures_Etale_TraceFlatLocalSections

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Stalk components of unit images, and local representatives -/

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.TraceFlat

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
  {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Y)
  (F : SmallEtaleAbelianSheaf Y)

local notation "G" => Functor.obj (smallEtalePullback f) F
local notation "H" => Functor.obj (smallEtalePushforward f) G

theorem component_germ_unit (U : Y.Etale) (u : (Scheme.pointSmallEtale s).fiber.obj U)
    (t : FibPt f s) (b : ToType (F.obj.obj (op U))) :
    (componentIso f s F t).hom
      ((Scheme.pointSmallEtale t.val).toPresheafFiber
        ((smallEtaleBaseChange f).obj U) (liftPt f s t u) (G).obj
        (((smallEtalePullbackPushforwardAdjunction f).unit.app F).hom.app (op U) b)) =
    (Scheme.pointSmallEtale s).toPresheafFiber U u F.obj b := by
  let pt := Scheme.pointSmallEtale s
  let η := (smallEtalePullbackPushforwardAdjunction f).unit.app F
  let m := stalkMap f s G t
  let q := (componentIso f s F t).hom
  have h₁ := toPresheafFiber_stalkMap_apply f s G t U u (η.hom.app (op U) b)
  have h₂ := pt.toPresheafFiber_naturality_apply η.hom U u b
  have h₃ := ConcreteCategory.congr_hom (unit_traceComponent f s F t)
    (pt.toPresheafFiber U u F.obj b)
  change q (m (pt.sheafFiber.map η (pt.toPresheafFiber U u F.obj b))) = _ at h₃
  exact (congrArg (fun z ↦ q z) (h₁.symm.trans (congrArg (fun z ↦ m z) h₂.symm))).trans h₃

set_option backward.isDefEq.respectTransparency.types false in

theorem exists_component_unit_refinement (U : Y.Etale)
    (u : (Scheme.pointSmallEtale s).fiber.obj U) (t : FibPt f s)
    (a : ToType ((H).obj.obj (op U))) (b : ToType (F.obj.obj (op U)))
    (hb : (Scheme.pointSmallEtale s).toPresheafFiber U u F.obj b =
      traceComponent f s F t ((Scheme.pointSmallEtale s).toPresheafFiber U u (H).obj a)) :
    ∃ (W : X.Etale) (k : W ⟶ (smallEtaleBaseChange f).obj U)
      (w : (Scheme.pointSmallEtale t.val).fiber.obj W),
      (Scheme.pointSmallEtale t.val).fiber.map k w = liftPt f s t u ∧
      (G).obj.map k.op a =
        (G).obj.map k.op (((smallEtalePullbackPushforwardAdjunction f).unit.app F).hom.app (op U) b) := by
  let φ := Scheme.pointSmallEtale t.val
  let η := (smallEtalePullbackPushforwardAdjunction f).unit.app F
  apply (φ.toPresheafFiber_eq_iff' _ (liftPt f s t u) a (η.hom.app (op U) b)).mp
  apply (ConcreteCategory.bijective_of_isIso (componentIso f s F t).hom).1
  have h₁ := toPresheafFiber_stalkMap_apply f s G t U u a
  have h₂ := component_germ_unit f s F U u t b
  exact (congrArg (fun z ↦ (componentIso f s F t).hom z) h₁.symm).trans (hb.symm.trans h₂.symm)

end WeilConjectures.Etale.TraceFlat


