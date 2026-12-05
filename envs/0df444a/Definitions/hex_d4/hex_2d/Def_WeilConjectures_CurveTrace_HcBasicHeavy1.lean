-- Prove2me | Definitions.hex_d4.hex_2d.Def_WeilConjectures_CurveTrace_HcBasicHeavy1
-- name    : WeilConjectures_CurveTrace_HcBasicHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:18:11.583243+00:00
-- url     : https://prove2.me/theorems/d42d2733-a2dd-5595-9d07-7ae6d0ffa6ed
-- title:
--   The low-degree excision sequence
-- statement:
--   `bdryZ i F`: the connecting map $H^0(Z,i^{*}F)\to H^1_c$; $H^0_c\to H^0$ is injective and the image of `bdryZ` is the kernel of $H^1_c\to H^1$ (`HcToH_zero_injective`, `range_bdryZ`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 70.8 (tag 095L): the exact sequence $0\to j_!j^{-1}F\to F\to i_*i^{-1}F\to 0$, p. 116. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_ea.hex_c7.Thm_WeilConjectures_Etale_excision_shortExact
import Definitions.hex_3b.hex_7f.Def_WeilConjectures_CurveTrace_HcBasic

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The low-degree excision sequence -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.CurveTrace

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

section Abstract

universe u

variable {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
  [HasSheafify J Ab.{u + 1}] [HasExt.{u + 1} (Sheaf J Ab.{u + 1})]
  {S : ShortComplex (Sheaf J Ab.{u + 1})} (hS : S.ShortExact)

variable {G : Type*} [AddCommGroup G] (e : S.X₃.H 0 ≃+ G)

end Abstract

variable {Z X : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]

/-- The connecting map `H^0(Z, i^* F) → H^1_c`. -/
def bdryZ (F : SmallEtaleAbelianSheaf X) : ((smallEtalePullback i).obj F).H 0 →+ Hc i F 1 :=
  (bdry (WeilConjectures.Etale.excision_shortExact i F) 0).comp (eZ i F).symm.toAddMonoidHom

theorem HcToH_zero_injective (F : SmallEtaleAbelianSheaf X) :
    Function.Injective (HcToH i F 0) :=
  H_map_f_zero_injective (WeilConjectures.Etale.excision_shortExact i F)

theorem range_bdryZ (F : SmallEtaleAbelianSheaf X) : (bdryZ i F).range = (HcToH i F 1).ker :=
  range_bdry_comp (WeilConjectures.Etale.excision_shortExact i F) (eZ i F)

section FiniteZ

variable {k : Type} [Field k] [IsSepClosed k] (c : X ⟶ Spec (CommRingCat.of k))
  [IsFinite (i ≫ c)]

end FiniteZ

end WeilConjectures.CurveTrace


