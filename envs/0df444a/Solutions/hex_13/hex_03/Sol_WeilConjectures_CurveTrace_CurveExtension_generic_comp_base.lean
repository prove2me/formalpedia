-- Prove2me | solution 1 for WeilConjectures.CurveTrace.CurveExtension.generic_comp_base
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:09:30.027248+00:00
-- url     : https://prove2.me/submissions/138c99ad-c693-44ee-966f-b683bef7dbc0

import Mathlib
import Definitions.hex_00.hex_45.Def_WeilConjectures_Etale_CurveCharts

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.CurveExtension.generic_comp_base`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicCurve
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.CurveExtension

set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k]
  (c : X ⟶ Spec (CommRingCat.of k))

/-- The generic point composed with the structure map -/
theorem _root_.solution : genericMap X ≫ c =
    Spec.map (CommRingCat.ofHom (baseToFunctionField c)) := by
  refine ext_of_isAffine ?_
  have h1 : (Spec.map (CommRingCat.ofHom (baseToFunctionField c))).appTop =
      (Scheme.ΓSpecIso (CommRingCat.of k)).hom ≫ CommRingCat.ofHom (baseToFunctionField c) ≫
        (Scheme.ΓSpecIso (X.presheaf.stalk (genericPoint X))).inv := by
    rw [← Iso.inv_comp_eq]
    exact (Scheme.ΓSpecIso_inv_naturality _).symm
  have h2 : CommRingCat.ofHom (baseToFunctionField c) =
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ c.appTop ≫
        X.presheaf.germ ⊤ (genericPoint X) trivial := by
    ext a
    rfl
  have h3 : (Spec (X.presheaf.stalk (genericPoint X))).presheaf.map
      (homOfLE (le_top : (⊤ : (Spec (X.presheaf.stalk (genericPoint X))).Opens) ≤ ⊤)).op =
        𝟙 _ := by
    rw [show (homOfLE _).op = 𝟙 (Opposite.op ⊤) from Subsingleton.elim _ _]
    exact CategoryTheory.Functor.map_id _ _
  change (X.fromSpecStalk (genericPoint X) ≫ c).appTop = _
  rw [Scheme.Hom.comp_appTop, Scheme.fromSpecStalk_appTop, h3, Category.comp_id, h1, h2]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

variable [SmoothOfRelativeDimension 1 c] [PerfectField k] [Infinite k]

end WeilConjectures.CurveTrace.CurveExtension
end

end
