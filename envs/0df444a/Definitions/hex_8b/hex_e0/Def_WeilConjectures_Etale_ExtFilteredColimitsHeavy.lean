-- Prove2me | Definitions.hex_8b.hex_e0.Def_WeilConjectures_Etale_ExtFilteredColimitsHeavy
-- name    : WeilConjectures_Etale_ExtFilteredColimitsHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T19:14:23.537292+00:00
-- url     : https://prove2.me/theorems/8be0091e-36b8-5312-be12-14c32ca24fde
-- title:
--   Ext commutes with filtered colimits by dimension shifting
-- statement:
--   Let $\mathcal C$ be abelian with enough injectives and exact colimits of shape $K$ (filtered). If $\operatorname{Hom}(A,-)$ commutes with colimits of shape $K$ and $\operatorname{Ext}^{q+1}(A,\varinjlim I)=0$ for every diagram of injectives $I$, then $\operatorname{Ext}^q(A,-)$ commutes with colimits of shape $K$ for all $q$ (`extCommutes`).
--
--   **Formalization Note.** Companion file of `WeilConjectures_Etale_ExtFilteredColimits`: it holds the results of that file whose proofs use separately published theorems (imported as statements), so that the main file stays free of them.
-- source:
--   Stacks Project, Tag 03Q5 (proof of 03Q6); not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Theorems.hex_8a.hex_7e.Thm_WeilConjectures_Etale_CohColim_extCommutes_succ
import Mathlib
import Definitions.hex_a5.hex_34.Def_WeilConjectures_Etale_ExtFilteredColimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Ext commutes with filtered colimits by dimension shifting -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian

namespace WeilConjectures.Etale.CohColim

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe w v u v' u'

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

variable {K : Type u'} [Category.{v'} K]

section Induction

variable [EnoughInjectives C] [IsFiltered K] [HasColimitsOfShape K C]
  [HasExactColimitsOfShape K C] [∀ (D : K ⥤ C) (j : K), HasProduct (injFam D j)]

variable (A : C)

theorem extCommutes_colimit
    (h0 : ∀ D : K ⥤ C, ExtCommutes A D (colimit.cocone D) 0)
    (hac : ∀ I : K ⥤ C, (∀ k, Injective (I.obj k)) →
      ∀ q : ℕ, Subsingleton (Ext A (colimit I) (q + 1))) :
    ∀ (q : ℕ) (D : K ⥤ C), ExtCommutes A D (colimit.cocone D) q
  | 0 => h0
  | q + 1 => extCommutes_succ A q (extCommutes_colimit h0 hac q) (fun I hI ↦ hac I hI q)

theorem extCommutes
    (h0 : ∀ D : K ⥤ C, ExtCommutes A D (colimit.cocone D) 0)
    (hac : ∀ I : K ⥤ C, (∀ k, Injective (I.obj k)) →
      ∀ q : ℕ, Subsingleton (Ext A (colimit I) (q + 1)))
    (q : ℕ) {D : K ⥤ C} {c : Cocone D} (hc : IsColimit c) : ExtCommutes A D c q :=
  (extCommutes_colimit A h0 hac q D).of_isColimit (colimit.isColimit D) hc

end Induction

end WeilConjectures.Etale.CohColim


