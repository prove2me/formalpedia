-- Prove2me | Definitions.hex_ae.hex_ad.Def_WeilConjectures_TraceFormula_AdditivityCompactSheafHeavy1
-- name    : WeilConjectures_TraceFormula_AdditivityCompactSheafHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:01:23.982923+00:00
-- url     : https://prove2.me/theorems/aeade640-4ab4-5f75-9a42-418a3cfd596a
-- title:
--   The counit of extension by zero is an isomorphism off the removed closed set
-- statement:
--   For a closed immersion $k:T\to Z$ with open complement $j$, and a sheaf $F$ on $Z$ with $k^*F=0$, the counit $j_!j^{*}F\to F$ is an isomorphism (`isIso_shriek_counit_of_isZero`).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 70.8 (tag 095L), p. 116 (the excision sequence $0\to j_!j^{-1}F\to F\to i_*i^{-1}F\to 0$). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_ea.hex_c7.Thm_WeilConjectures_Etale_excision_shortExact
import Definitions.hex_8e.hex_47.Def_WeilConjectures_TraceFormula_AdditivityCompactSheaf

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The counit of extension by zero is an isomorphism off the removed closed set -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite Abelian

namespace WeilConjectures.TraceFormula.Additivity

open WeilConjectures.Etale WeilConjectures.CurveTrace WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false

lemma isIso_shriek_counit_of_isZero {Z T : Scheme.{0}} (k : T ⟶ Z) [IsClosedImmersion k]
    (F : SmallEtaleAbelianSheaf Z) (hT : IsZero ((smallEtalePullback k).obj F)) :
    IsIso ((shriekAdj (jCompl k)).counit.app F) := by
  have hS := WeilConjectures.Etale.excision_shortExact k F
  have : IsIso (excisionComplex k F).f :=
    hS.isIso_f_iff.2 (Functor.map_isZero (smallEtalePushforward k) hT)
  exact this

end WeilConjectures.TraceFormula.Additivity


