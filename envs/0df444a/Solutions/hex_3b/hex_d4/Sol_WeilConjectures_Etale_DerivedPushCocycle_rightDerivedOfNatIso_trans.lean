-- Prove2me | solution 1 for WeilConjectures.Etale.DerivedPushCocycle.rightDerivedOfNatIso_trans
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T07:38:40.063064+00:00
-- url     : https://prove2.me/submissions/4fd83a56-af07-45db-a1e6-12b3f9e505f0

import Mathlib
import Theorems.hex_48.hex_c3.Thm_WeilConjectures_Etale_DerivedPushCocycle_mapHomotopyCategoryPlusIso_hom_app_quotient
import Theorems.hex_61.hex_c4.Thm_WeilConjectures_Etale_DerivedPushCocycle_qh_quotient_map_congr
import Theorems.hex_e3.hex_e4.Thm_WeilConjectures_Etale_DerivedPushCocycle_rightDerivedOfNatIso_fac_app

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.DerivedPushCocycle.rightDerivedOfNatIso_trans`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale.DerivedPushCocycle

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]

variable [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]

variable [EnoughInjectives A] [EnoughInjectives B]

omit [EnoughInjectives B] in
/-- Composite natural isomorphisms induce composite isomorphisms of right derived functors -/
theorem _root_.solution {F G H : A ⥤ B} [F.Additive] [G.Additive] [H.Additive]
    (a : F ≅ G) (b : G ≅ H) :
    rightDerivedOfNatIso (a ≪≫ b) = rightDerivedOfNatIso a ≪≫ rightDerivedOfNatIso b := by
  apply Iso.ext
  apply Functor.rightDerived_ext F.rightDerivedFunctorPlus F.rightDerivedFunctorPlusUnit (HomotopyCategory.Plus.quasiIso A)
  refine NatTrans.ext (funext fun K => ?_)
  obtain ⟨L, rfl⟩ := HomotopyCategory.Plus.quotient_obj_surjective K
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Iso.trans_hom]
  rw [rightDerivedOfNatIso_fac_app (a ≪≫ b), rightDerivedOfNatIso_fac_app_assoc a,
    rightDerivedOfNatIso_fac_app b]
  simp only [mapHomotopyCategoryPlusIso_hom_app_quotient,
    ← CategoryTheory.Functor.map_comp_assoc, ← CategoryTheory.Functor.map_comp]
  refine qh_quotient_map_congr ?_ _
  ext n
  simp
  try erw [Category.comp_id, Category.id_comp]
  try erw [CategoryTheory.Functor.map_id]
  try rfl

end WeilConjectures.Etale.DerivedPushCocycle
end

end
