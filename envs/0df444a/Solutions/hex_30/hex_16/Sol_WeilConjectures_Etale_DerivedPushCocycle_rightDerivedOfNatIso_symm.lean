-- Prove2me | solution 1 for WeilConjectures.Etale.DerivedPushCocycle.rightDerivedOfNatIso_symm
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T07:56:39.856368+00:00
-- url     : https://prove2.me/submissions/ea9ae779-5a90-471f-9dec-c2b4b4272783

import Mathlib
import Theorems.hex_69.hex_7c.Thm_WeilConjectures_Etale_DerivedPushCocycle_rightDerivedOfNatIso_refl
import Theorems.hex_3b.hex_d4.Thm_WeilConjectures_Etale_DerivedPushCocycle_rightDerivedOfNatIso_trans

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.DerivedPushCocycle.rightDerivedOfNatIso_symm`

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
/-- Inverse natural isomorphisms induce inverse isomorphisms of right derived functors -/
theorem _root_.solution {F G : A ⥤ B} [F.Additive] [G.Additive] (a : F ≅ G) :
    rightDerivedOfNatIso a.symm = (rightDerivedOfNatIso a).symm := by
  have h := congrArg Iso.hom (rightDerivedOfNatIso_trans a a.symm)
  rw [Iso.self_symm_id, rightDerivedOfNatIso_refl, Iso.trans_hom, Iso.refl_hom] at h
  apply Iso.ext
  rw [Iso.symm_hom, ← Category.id_comp (rightDerivedOfNatIso a.symm).hom,
    ← (rightDerivedOfNatIso a).inv_hom_id, Category.assoc, ← h, Category.comp_id]

end WeilConjectures.Etale.DerivedPushCocycle
end

end
