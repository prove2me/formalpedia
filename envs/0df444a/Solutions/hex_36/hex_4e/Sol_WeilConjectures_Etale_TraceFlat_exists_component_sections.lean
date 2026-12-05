-- Prove2me | solution 1 for WeilConjectures.Etale.TraceFlat.exists_component_sections
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:26:45.735923+00:00
-- url     : https://prove2.me/submissions/fc4c56b5-8348-4b54-95c7-91ee309f007b

import Mathlib
import Definitions.hex_37.hex_8a.Def_WeilConjectures_Etale_TraceFlatLocalSections

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.TraceFlat.exists_component_sections`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.TraceFlat

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
  {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Y)
  (F : SmallEtaleAbelianSheaf Y)

local notation "G" => Functor.obj (smallEtalePullback f) F
local notation "H" => Functor.obj (smallEtalePushforward f) G

set_option backward.isDefEq.respectTransparency.types false in

/-- Stalk components of a section of $f_*f^{*}F$ are germs of sections -/
theorem _root_.solution (V : Y.Etale) (x : (Scheme.pointSmallEtale s).fiber.obj V)
    (a : ToType ((H).obj.obj (op V))) :
    ∃ (U : Y.Etale) (u : (Scheme.pointSmallEtale s).fiber.obj U) (g : U ⟶ V)
      (b : ∀ _ : FibPt f s, ToType (F.obj.obj (op U))),
      (Scheme.pointSmallEtale s).fiber.map g u = x ∧
      ∀ t, (Scheme.pointSmallEtale s).toPresheafFiber U u F.obj (b t) =
        traceComponent f s F t ((Scheme.pointSmallEtale s).toPresheafFiber V x (H).obj a) := by
  let pt := Scheme.pointSmallEtale s
  let : Finite (FibPt f s) := fibPt_finite
  let z (t : FibPt f s) := traceComponent f s F t (pt.toPresheafFiber V x (H).obj a)
  choose W w c hc using fun t : FibPt f s ↦
    pt.toPresheafFiber_jointly_surjective (P := F.obj) (z t)
  let D : Option (FibPt f s) → Y.Etale
    | none => V
    | some t => W t
  let d : (i : Option (FibPt f s)) → pt.fiber.obj (D i)
    | none => x
    | some t => w t
  obtain ⟨U, u, k, hk⟩ := exists_common_point_neighbourhood pt D d
  refine ⟨U, u, k none, fun t ↦ F.obj.map (k (some t)).op (c t), hk none, ?_⟩
  intro t
  exact (pt.toPresheafFiber_w_apply (k (some t)) u F.obj (c t)).trans
    ((congrArg (fun y ↦ pt.toPresheafFiber (W t) y F.obj (c t)) (hk (some t))).trans (hc t))

end WeilConjectures.Etale.TraceFlat
end

end
