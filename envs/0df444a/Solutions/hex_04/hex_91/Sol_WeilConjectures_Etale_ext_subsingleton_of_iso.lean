-- Prove2me | solution 1 for WeilConjectures.Etale.ext_subsingleton_of_iso
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:09:37.306302+00:00
-- url     : https://prove2.me/submissions/c2680037-cef1-448a-93f1-5fc05fc05d7b

import Mathlib
import Definitions.hex_52.hex_2d.Def_WeilConjectures_Etale_GenericLeray

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.ext_subsingleton_of_iso`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] {X : Scheme.{0}} (c : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X]
  [SmoothOfRelativeDimension 1 c]

section ExtIso

variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C) [HasSheafify J Ab.{1}]

variable [HasExt.{1} (Sheaf J Ab.{1})]

/-- Vanishing of Ext out of a free sheaf is invariant under isomorphism of objects -/
theorem _root_.solution {U U' : C} (e : U ≅ U') (F : Sheaf J Ab.{1}) (n : ℕ)
    (h : Subsingleton (Abelian.Ext (freeSheaf J U') F n)) :
    Subsingleton (Abelian.Ext (freeSheaf J U) F n) := by
  let i := freeSheafIso J e
  refine ⟨fun x y ↦ ?_⟩
  have hx : x = (Abelian.Ext.mk₀ i.hom).comp ((Abelian.Ext.mk₀ i.inv).comp x (zero_add n))
      (zero_add n) := by
    rw [← Abelian.Ext.comp_assoc_of_second_deg_zero, Abelian.Ext.mk₀_comp_mk₀, Iso.hom_inv_id,
      Abelian.Ext.mk₀_id_comp]
  have hy : y = (Abelian.Ext.mk₀ i.hom).comp ((Abelian.Ext.mk₀ i.inv).comp y (zero_add n))
      (zero_add n) := by
    rw [← Abelian.Ext.comp_assoc_of_second_deg_zero, Abelian.Ext.mk₀_comp_mk₀, Iso.hom_inv_id,
      Abelian.Ext.mk₀_id_comp]
  rw [hx, hy, Subsingleton.elim ((Abelian.Ext.mk₀ i.inv).comp x (zero_add n))
    ((Abelian.Ext.mk₀ i.inv).comp y (zero_add n))]

end ExtIso

end WeilConjectures.Etale
end

end
