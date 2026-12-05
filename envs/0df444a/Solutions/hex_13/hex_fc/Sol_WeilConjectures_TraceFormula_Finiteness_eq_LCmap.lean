-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.eq_LCmap
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T19:25:08.234051+00:00
-- url     : https://prove2.me/submissions/fc04d302-9487-46bb-82d0-6d8d4a9209f9

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_cb.hex_c1.Def_WeilConjectures_Etale_LocallyConstantFunctions
import Definitions.hex_a0.hex_d2.Def_WeilConjectures_Etale_LocallyConstantFunctionsComplement
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_26.hex_c3.Def_WeilConjectures_TraceFormula_FinitenessCdFieldConst

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.eq_LCmap`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.LocConstU

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

variable {X : Scheme.{u}} {A B : Ab.{u + 1}}

/-- Maps of constant sheaves on a one-point scheme are induced by group maps -/
theorem _root_.solution [Subsingleton X] (x₀ : X) (φ : LC (X := X) B ⟶ LC A) :
    φ = LCmap (lcHomAt x₀ φ) := by
  rw [← cancel_epi (phiLC (X := X) B)]
  apply Sheaf.hom_ext
  apply sheafify_hom_ext _ _ _ (LC A).property
  simp only [ObjectProperty.FullSubcategory.comp_hom]
  erw [← Category.assoc, toSheafify_phiLC, ← Category.assoc, toSheafify_phiLC]
  ext U b
  let t : U.unop ⟶ termObj X := (termIsTerminal X).from U.unop
  have hconst : (LocallyConstant.const U.unop.left b : LocallyConstant U.unop.left B) =
      (LC B).obj.map t.op (LocallyConstant.const (termObj X).left b) := rfl
  have hnat := congrArg (fun g ↦ g (LocallyConstant.const (termObj X).left b))
    (congrArg (fun g ↦ ConcreteCategory.hom g) (φ.hom.naturality t.op))
  simp only [ConcreteCategory.comp_apply] at hnat
  change φ.hom.app U (LocallyConstant.const U.unop.left b) =
    LocallyConstant.map (lcHomAt x₀ φ).hom (LocallyConstant.const U.unop.left b)
  rw [hconst, hnat]
  apply LocallyConstant.ext
  intro y
  change toLCf (φ.hom.app (op (termObj X)) (LocallyConstant.const _ b)) (t.left y) =
    toLCf (φ.hom.app (op (termObj X)) (LocallyConstant.const _ b)) x₀
  have : Subsingleton (termObj X).left := ‹Subsingleton X›
  rw [Subsingleton.elim (t.left y) x₀]

end WeilConjectures.TraceFormula.Finiteness
end

end
