-- Prove2me | solution 1 for WeilConjectures.Etale.res1_stageClass
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:35:07.157253+00:00
-- url     : https://prove2.me/submissions/59481068-f73b-49e5-b42a-ef9bc844cf88

import Mathlib
import Theorems.hex_88.hex_22.Thm_WeilConjectures_Etale_CohPb_pbExt_comp
import Theorems.hex_c3.hex_85.Thm_WeilConjectures_Etale_ext_shape1
import Theorems.hex_23.hex_83.Thm_WeilConjectures_Etale_ext_shape2
import Theorems.hex_d1.hex_a3.Thm_WeilConjectures_Etale_gabberRes_eq_pbExt
import Theorems.hex_e0.hex_aa.Thm_WeilConjectures_Etale_stageSec_bcComp

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.res1_stageClass`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.CohPb

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

variable {A B C : Scheme.{u}}

lemma pbExt_comp_mk₀ (a : A ⟶ B) (q : ℕ) {G G' : SmallEtaleAbelianSheaf B} (φ : G ⟶ G')
    (W : B.Etale) x :
    pbExt a q G' W (x.comp (Ext.mk₀ φ) (add_zero q)) =
      (pbExt a q G W x).comp (Ext.mk₀ ((smallEtalePullback a).map φ)) (add_zero q) := by
  rw [pbExt_apply, pbExt_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_third_deg_zero]

end WeilConjectures.Etale.CohPb
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.P1Proper.Torsor0A5G
open WeilConjectures.Etale.CohPb

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

/-- Restriction of a stage class -/
theorem _root_.solution {Y : Scheme.{u}} (W : Y.Etale) {T : Scheme.{u}} (π : T ⟶ W.left)
    (M : Ab.{u + 1}) (x : Ext (freeSheaf (smallEtaleSiteTopology Y) W) (const Y M) 1) :
    res1 π M (stageClass W M x) =
      ((Ext.mk₀ ((freeSheafFunctor _).map (stageSec W π))).comp
        (pbExt (π ≫ W.hom) 1 (const Y M) W x) (zero_add 1)).comp
        (Ext.mk₀ (constIso (π ≫ W.hom) M).hom) (add_zero 1) := by
  have hL : res1 π M (stageClass W M x) =
      (WeilConjectures.Etale.GabberAffine.res π (const W.left M) 1 (stageClass W M x)).comp
        (Ext.mk₀ (constIso π M).hom) (add_zero 1) := rfl
  rw [hL, gabberRes_eq_pbExt, stageClass, pbExt_comp_mk₀]
  erw [pbExt_naturality]
  rw [pbExt_comp]
  rw [WeilConjectures.Etale.ext_shape1, WeilConjectures.Etale.ext_shape2, ← Functor.map_comp, ← Functor.map_comp, stageSec_bcComp]
  have h2 := constIso_comp_hom W.hom π M
  congr 2
  exact h2.symm

end WeilConjectures.Etale
end

end
