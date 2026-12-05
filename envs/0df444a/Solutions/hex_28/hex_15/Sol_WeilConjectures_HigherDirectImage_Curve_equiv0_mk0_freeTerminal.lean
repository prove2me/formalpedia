-- Prove2me | solution 1 for WeilConjectures.HigherDirectImage.Curve.equiv0_mk0_freeTerminal
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T19:11:12.058971+00:00
-- url     : https://prove2.me/submissions/dbdffd29-d3d8-4dec-8bb2-e80bf9f981fb

import Mathlib
import Definitions.hex_72.hex_2b.Def_WeilConjectures_HigherDirectImage_CurveDivMV

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.HigherDirectImage.Curve.equiv0_mk0_freeTerminal`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

section Free
universe u
variable {C : Type (u + 1)} [Category.{u} C] (J : GrothendieckTopology C)
  [HasSheafify J Ab.{u + 1}]

end Free

variable {X : Scheme.{0}}

/-- Degree-zero cohomology and maps from the free sheaf -/
theorem _root_.solution (F : SmallEtaleAbelianSheaf X)
    (α : freeSheaf (smallEtaleSiteTopology X) (termObj X) ⟶ F) :
    Sheaf.H.equiv₀ F (termIsTerminal X)
        (Ext.mk₀ ((freeSheafTerminalIso _ (termIsTerminal X)).inv ≫ α)) =
      homFreeSheafEquiv _ _ F α := by
  rw [equiv₀_mk₀, Adjunction.homEquiv_unit]
  change α.hom.app _ (((freeSheafTerminalIso _ (termIsTerminal X)).inv.hom.app _)
    (((constantSheafAdj (smallEtaleSiteTopology X) Ab.{1} (termIsTerminal X)).unit.app _) _)) = _
  rw [constantSheafAdj, Adjunction.comp_unit_app, homFreeSheafEquiv_eq]
  congr 1
  change (sheafifyMap _ (freePresheafTerminalIso (termIsTerminal X)).inv).app _
    ((toSheafify (smallEtaleSiteTopology X) ((Functor.const (SmallEtaleSite X)ᵒᵖ).obj
      (AddCommGrpCat.of (ULift.{1, 0} ℤ)))).app (op (termObj X)) (ULift.up 1)) = _
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← toSheafify_naturality,
    NatTrans.comp_app, ConcreteCategory.comp_apply]
  congr 1

variable [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]

section Construction

end Construction

section Main

variable [IsProper c]

end Main

end WeilConjectures.HigherDirectImage.Curve
end

end
