-- Prove2me | Definitions.hex_ac.hex_4a.Def_WeilConjectures_Etale_PointSheafHeavy
-- name    : WeilConjectures_Etale_PointSheafHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T19:38:51.754945+00:00
-- url     : https://prove2.me/theorems/ac4a2ca0-3600-58e9-9257-08a57935e34b
-- title:
--   The sheaf of finitely supported functions on points is acyclic
-- statement:
--   Under the hypotheses of `Etale_PointSheaf`, $\operatorname{Ext}^{p+1}(\mathbb Z[U],D)=0$ for $U\in Q$ (`ext_D_subsingleton`), and if the final object is in $Q$, $H^{p+1}(D)=0$ (`H_D_subsingleton`).
--
--   **Formalization Note.** Companion file of `WeilConjectures_Etale_PointSheaf`: it holds the results of that file whose proofs use separately published theorems (imported as statements), so that the main file stays free of them.
-- source:
--   Auxiliary material of this formalization (étale cohomology of curves), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_88.hex_4e.Def_WeilConjectures_Etale_Cartan
import Definitions.hex_76.hex_97.Def_WeilConjectures_Etale_Cech
import Definitions.hex_99.hex_cc.Def_WeilConjectures_Etale_CechInjectiveAcyclic
import Definitions.hex_74.hex_0d.Def_WeilConjectures_Etale_FreeSheaf
import Definitions.hex_59.hex_ed.Def_WeilConjectures_Etale_FreeTerminal
import Definitions.hex_8f.hex_88.Def_WeilConjectures_Etale_CechInjectiveAcyclicHeavy
import Definitions.hex_0d.hex_4b.Def_WeilConjectures_Etale_PointSheaf

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The sheaf of finitely supported functions on points is acyclic -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace WeilConjectures.Etale.Cech

universe u

variable {C : Type (u + 1)} [Category.{u} C] [HasFiniteWidePullbacks C] [HasPullbacks C]
  (Pt : C ⥤ Type u) (Q : Set C)

variable {Pt Q}

variable {J : GrothendieckTopology C} (hP : PointData Pt Q J)

section Vanishing

variable [HasSheafify J AddCommGrpCat.{u + 1}] [HasExt.{u + 1} (Sheaf J AddCommGrpCat.{u + 1})]
  [EnoughInjectives (Sheaf J AddCommGrpCat.{u + 1})]

theorem ext_D_subsingleton {U : C} (hU : U ∈ Q) (p : ℕ) :
    Subsingleton (Abelian.Ext (freeSheaf J U) (Dsheaf hP) (p + 1)) :=
  cartan (pointCartanData hP) (cechAcyclicFor_D hP) hU p

theorem H_D_subsingleton {T : C} (hT : IsTerminal T) (hTQ : T ∈ Q) (p : ℕ) :
    Subsingleton ((Dsheaf hP).H (p + 1)) :=
  subsingleton_H_of_ext J hT _ _ (ext_D_subsingleton hP hTQ p)

end Vanishing

end WeilConjectures.Etale.Cech


