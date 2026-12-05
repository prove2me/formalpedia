-- Prove2me | Definitions.hex_3c.hex_71.Def_WeilConjectures_CurveTrace_PerfectFiniteStalkNaturality
-- name    : WeilConjectures_CurveTrace_PerfectFiniteStalkNaturality
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T04:56:23.728638+00:00
-- url     : https://prove2.me/theorems/3c7121cb-6882-5aa8-94c4-cded729da3b6
-- title:
--   Naturality of stalk components of a pushforward
-- statement:
--   For $f:Y\to X$, a geometric point $s$ and a fibre point $t$, the stalk component at $t$ of $f_*$ is natural in the sheaf (`finiteStalkMap_naturality`).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 55.2 (tag 03QP): for $f$ finite, $(f_*F)_{\bar y}=\bigoplus_{f(\bar x)=\bar y}F_{\bar x}$ and $R^qf_*F=0$ for $q\ge1$, p. 83. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Naturality of stalk components of a pushforward -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Scheme.{0}} (f : Y ⟶ X) {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ X) {F H : SmallEtaleAbelianSheaf Y} (a : F ⟶ H)
  (t : FibPt f s)

theorem finiteStalkMap_naturality :
    ((Scheme.pointSmallEtale s).sheafFiber (A := Ab.{1})).map ((smallEtalePushforward f).map a) ≫
      stalkMap f s H t =
    stalkMap f s F t ≫ ((Scheme.pointSmallEtale t.val).sheafFiber (A := Ab.{1})).map a := by
  apply (Scheme.pointSmallEtale s).presheafFiber_hom_ext
  intro V x
  change (Scheme.pointSmallEtale s).toPresheafFiber V x ((smallEtalePushforward f).obj F).obj ≫
      ((Scheme.pointSmallEtale s).presheafFiber.map ((smallEtalePushforward f).map a).hom ≫ stalkMap f s H t) =
    (Scheme.pointSmallEtale s).toPresheafFiber V x ((smallEtalePushforward f).obj F).obj ≫
      (stalkMap f s F t ≫ (Scheme.pointSmallEtale t.val).presheafFiber.map a.hom)
  rw [← Category.assoc, (Scheme.pointSmallEtale s).toPresheafFiber_naturality,
    Category.assoc, toPresheafFiber_stalkMap]
  rw [← Category.assoc, toPresheafFiber_stalkMap,
    (Scheme.pointSmallEtale t.val).toPresheafFiber_naturality]
  rfl

variable [IsFinite f] [IsAlgClosed Ω]

end WeilConjectures.CurveTrace


