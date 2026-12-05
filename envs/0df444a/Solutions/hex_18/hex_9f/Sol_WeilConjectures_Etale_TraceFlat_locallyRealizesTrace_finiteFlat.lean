-- Prove2me | solution 1 for WeilConjectures.Etale.TraceFlat.locallyRealizesTrace_finiteFlat
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:26:16.188167+00:00
-- url     : https://prove2.me/submissions/99256f90-daa1-4ba3-b22e-337a7a136d8e

import Mathlib
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
import Theorems.hex_38.hex_9f.Thm_WeilConjectures_Etale_TraceFlat_exists_split_section
import Theorems.hex_38.hex_48.Thm_WeilConjectures_Etale_TraceFlat_exists_traceSection_near_split

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.TraceFlat.locallyRealizesTrace_finiteFlat`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.TraceFlat

variable {X Y : Scheme.{0}} (f : X ⟶ Y)

variable [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]
  (F : SmallEtaleAbelianSheaf Y)

local notation "G" => Functor.obj (smallEtalePullback f) F
local notation "H" => Functor.obj (smallEtalePushforward f) G

set_option backward.isDefEq.respectTransparency.types false in
/-- A finite flat morphism locally realizes its trace -/
theorem _root_.solution : LocallyRealizesTrace f F := by
  intro V a v
  let q := algPt V.left v
  let s := q ≫ V.hom
  let x : (Scheme.pointSmallEtale s).fiber.obj V := Over.homMk q rfl
  let : Finite (FibPt f s) := fibPt_finite
  obtain ⟨U, u, g, P, i, b, _, hg, hi, hc, hd, _, ha⟩ :=
    exists_split_section f s F V x a
  let u₀ : Spec (.of (AlgebraicClosure (V.left.residueField v))) ⟶ U.left := u.left
  obtain ⟨W, k, c, hcov, htr⟩ := exists_traceSection_near_split f F U
    (u₀ default) i hi hc hd ((H).obj.map g.op a) b ha
  have hleft : u₀ ≫ g.left = q := congrArg (fun z ↦ z.left) hg
  obtain ⟨w, hw⟩ := hcov
  have hwv : (k ≫ g).left w = v := by
    change g.left (k.left w) = v
    rw [hw, ← Scheme.Hom.comp_apply, hleft, algPt_default]
  refine ⟨W, k ≫ g, c, ⟨w, hwv⟩, ?_⟩
  rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
  exact htr

end WeilConjectures.Etale.TraceFlat
end

end
