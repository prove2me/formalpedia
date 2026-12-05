-- Prove2me | solution 1 for WeilConjectures.Etale.exists_res1_eq_of_isLimit
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:39:20.268845+00:00
-- url     : https://prove2.me/submissions/28e8b812-6616-491d-a410-84b9a8d8fcdf

import Mathlib
import Definitions.hex_4c.hex_df.Def_WeilConjectures_Etale_CohPullbackHeavy
import Theorems.hex_60.hex_4a.Thm_WeilConjectures_Etale_ProLim_mu_surjective
import Theorems.hex_02.hex_d6.Thm_WeilConjectures_Etale_res1_stageClass

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_res1_eq_of_isLimit`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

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

/-- $H^1$ of a limit is the colimit of the $H^1$ (surjectivity) -/
theorem _root_.solution {Y : Scheme.{u}} {I : Type u} [SmallCategory I]
    [IsCofiltered I] {E : I ⥤ Y.Etale} {c : Cone (ProLim.Ed E)} (hc : IsLimit c)
    (p : c.pt ⟶ Y) (hp : ∀ i, c.π.app i ≫ (E.obj i).hom = p)
    [∀ {i j : I} (a : i ⟶ j), IsAffineHom (E.map a).left] [∀ i, CompactSpace (E.obj i).left]
    [∀ i, QuasiSeparatedSpace (E.obj i).left] (M : Ab.{u + 1}) (z : H1 c.pt M) :
    ∃ (j : I) (ξ : H1 (E.obj j).left M), res1 (c.π.app j) M ξ = z := by
  let ι : (pstar p).obj (const Y M) ≅ const c.pt M := (pstarIso p).app _ ≪≫ constIso p M
  obtain ⟨j, x, hx⟩ := ProLim.mu_surjective hc p hp 1 (const Y M)
    (z.comp (Ext.mk₀ ι.inv) (add_zero 1))
  refine ⟨j, stageClass (E.obj j) M x, ?_⟩
  have hz : z = (ProLim.mu p hp 1 (const Y M) j x).comp (Ext.mk₀ ι.hom) (add_zero 1) := by
    rw [hx, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Iso.inv_hom_id, Ext.comp_mk₀_id]
  rw [hz]
  refine (res1_stageClass (E.obj j) (c.π.app j) M x).trans ?_
  obtain rfl : p = c.π.app j ≫ (E.obj j).hom := (hp j).symm
  have hg : ProLim.gamma (c.π.app j ≫ (E.obj j).hom) hp j = stageSec (E.obj j) (c.π.app j) :=
    MorphismProperty.Over.Hom.ext rfl
  rw [ProLim.mu_apply, hg, pbExt_eq_pstar]
  simp only [ι, Iso.trans_hom, Iso.app_hom, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    ← Ext.comp_assoc_of_second_deg_zero]
  rfl

end WeilConjectures.Etale
end

end
