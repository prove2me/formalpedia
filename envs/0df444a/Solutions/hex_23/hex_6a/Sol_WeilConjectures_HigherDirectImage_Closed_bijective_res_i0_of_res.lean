-- Prove2me | solution 1 for WeilConjectures.HigherDirectImage.Closed.bijective_res_i0_of_res
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T18:23:22.460273+00:00
-- url     : https://prove2.me/submissions/f9fc750e-d23a-4236-89d4-8f0189a5a9f9

import Mathlib
import Definitions.hex_ed.hex_85.Def_WeilConjectures_Etale_FiniteBaseChangeHeavy
import Definitions.hex_70.hex_cd.Def_WeilConjectures_HigherDirectImage_CurveResBCHeavy
import Definitions.hex_a7.hex_4a.Def_WeilConjectures_HigherDirectImage_CurveResFiniteHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.HigherDirectImage.Closed.bijective_res_i0_of_res`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Closed

open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.ElemFib WeilConjectures.Etale.GabberAffine WeilConjectures.HigherDirectImage.Res WeilConjectures.Etale.ProperBaseChangeP1

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section Res

variable {A : Type} [CommRing A] (D : ElemFibData A)
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A))

/-- Bijective restriction to the closed fibre of an elementary fibration -/
theorem _root_.solution (q : ℕ) (G : SmallEtaleAbelianSheaf (XO D s))
    (hres : Function.Bijective (res (iP1 (mSh s)) ((smallEtalePushforward (πO D s)).obj G) q)) :
    Function.Bijective (res (i0 D s) G q) := by
  have h := isPullback_π0 D s
  have hbc := CohPb.ext_postcomp_bijective
    (X := freeSheaf (smallEtaleSiteTopology _) (topEtale _)) ((bcIso h).app G) q
  have e : ⇑(res (i0 D s) G q) = (hfin (π0 D s) _ q) ∘
      (fun z ↦ z.comp (Ext.mk₀ ((bcIso h).app G).hom) (add_zero q)) ∘
        (res (iP1 (mSh s)) _ q) ∘ (hfinEquiv (πO D s) G q).symm := by
    funext x
    obtain ⟨y, rfl⟩ := (hfinEquiv (πO D s) G q).surjective x
    simp only [Function.comp_apply, AddEquiv.symm_apply_apply]
    exact res_hfin h G q y
  rw [e]
  exact (hfin_bijective _ _ q).comp (hbc.comp (hres.comp (hfinEquiv _ G q).symm.bijective))

end Res

section PhiRes

universe u

variable {S Y : Scheme.{u}}
  {Ω Ω' : Type u}
  [Field Ω]
  [IsSepClosed Ω]
  [Field Ω']
  [IsSepClosed Ω']
  {s : Spec (.of Ω) ⟶ S}
  (f : Y ⟶ S)
  [QuasiCompact f]
  [QuasiSeparated f]

end PhiRes

section XO

variable {A : Type}
  [CommRing A]
  (D : ElemFibData A)
  {Ω Ω' : Type}
  [Field Ω]
  [IsSepClosed Ω]
  [Field Ω']
  [IsSepClosed Ω']
  {s : Spec (.of Ω) ⟶ Spec (.of A)}

end XO

section ClosedSp

variable {A : Type}
  [CommRing A]
  (D : ElemFibData A)
  {Ω Ω' : Type}
  [Field Ω]
  [IsSepClosed Ω]
  [Field Ω']
  [IsSepClosed Ω']
  {s : Spec (.of Ω) ⟶ Spec (.of A)}
  (K : Type)
  [Field K]
  [PerfectField K]
  [Algebra K A]
  [Algebra.FiniteType K A]

end ClosedSp

end WeilConjectures.HigherDirectImage.Closed
end

end
