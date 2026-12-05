-- Prove2me | Definitions.hex_8f.hex_88.Def_WeilConjectures_Etale_CechInjectiveAcyclicHeavy
-- name    : WeilConjectures_Etale_CechInjectiveAcyclicHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T19:37:20.413622+00:00
-- url     : https://prove2.me/theorems/8f882697-8c22-5742-8676-e027cd95fa31
-- title:
--   Čech-acyclic sheaves have vanishing higher Ext from free sheaves
-- statement:
--   For Cartan data $D$ and an abelian sheaf $F$ that is Čech acyclic for $D$, $\operatorname{Ext}^{p+1}(\mathbb Z[U],F)=0$ for every $U$ in the base class and every $p$ (`cartan`): Čech acyclicity implies acyclicity.
--
--   **Formalization Note.** Companion file of `WeilConjectures_Etale_CechInjectiveAcyclic`: it holds the results of that file whose proofs use separately published theorems (imported as statements), so that the main file stays free of them.
-- source:
--   H. Cartan's lemma (e.g. Stacks Project, Čech cohomology chapter); not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_88.hex_4e.Def_WeilConjectures_Etale_Cartan
import Definitions.hex_76.hex_97.Def_WeilConjectures_Etale_Cech
import Definitions.hex_74.hex_0d.Def_WeilConjectures_Etale_FreeSheaf
import Theorems.hex_1c.hex_07.Thm_WeilConjectures_Etale_Cech_ext_subsingleton_of_cechAcyclic
import Definitions.hex_99.hex_cc.Def_WeilConjectures_Etale_CechInjectiveAcyclic

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Čech-acyclic sheaves have vanishing higher Ext from free sheaves -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace WeilConjectures.Etale.Cech

universe u

variable {C : Type (u + 1)} [Category.{u} C] [HasFiniteWidePullbacks C] {U : C}
  (𝒰 : Family.{u + 1} U)

variable {𝒰}

variable (𝒰)

section Injective

variable {J : GrothendieckTopology C} [HasSheafify J AddCommGrpCat.{u + 1}]

variable [HasExt.{u + 1} (Sheaf J AddCommGrpCat.{u + 1})]
  [EnoughInjectives (Sheaf J AddCommGrpCat.{u + 1})]

theorem cartan (D : CartanData J) {F : Sheaf J AddCommGrpCat.{u + 1}} (hF : CechAcyclicFor D F)
    {U : C} (hU : U ∈ D.𝔅) (p : ℕ) : Subsingleton (Abelian.Ext (freeSheaf J U) F (p + 1)) :=
  ext_subsingleton_of_cechAcyclic (hasCechAcyclicEmbedding D) p F hF U hU

end Injective

end WeilConjectures.Etale.Cech


