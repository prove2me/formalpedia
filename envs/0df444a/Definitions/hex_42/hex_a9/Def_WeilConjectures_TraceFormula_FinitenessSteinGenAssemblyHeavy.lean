-- Prove2me | Definitions.hex_42.hex_a9.Def_WeilConjectures_TraceFormula_FinitenessSteinGenAssemblyHeavy
-- name    : WeilConjectures_TraceFormula_FinitenessSteinGenAssemblyHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:10:00.894927+00:00
-- url     : https://prove2.me/theorems/42a9bec3-45a0-5c15-860f-897544d043fc
-- title:
--   Elementary fibrations from finite étale covers
-- statement:
--   Under `NormalizationFiniteHyp` and `RadicialSmoothHyp`, a finite étale integral cover of $\mathbb P^1_A\setminus D_0$ admits an elementary fibration (`exists_elemFib_of_finiteEtale`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_77.hex_67.Def_WeilConjectures_TraceFormula_FinitenessSteinGenShrink
import Theorems.hex_ab.hex_f1.Thm_WeilConjectures_TraceFormula_Finiteness_exists_away_goodCompactification_etale
import Theorems.hex_e9.hex_d2.Thm_WeilConjectures_TraceFormula_Finiteness_nonempty_of_goodCompactification
import Definitions.hex_ee.hex_e7.Def_WeilConjectures_TraceFormula_FinitenessSteinGenIntegralHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Elementary fibrations from finite étale covers -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.ProjLine

set_option backward.isDefEq.respectTransparency.types false

theorem exists_elemFib_of_finiteEtale (hNF : NormalizationFiniteHyp)
    (hRS : RadicialSmoothHyp) (K : Type) [Field K] [PerfectField K]
    (A : Type) [CommRing A] [IsDomain A] [Algebra K A] [Algebra.FiniteType K A]
    {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0] [IsFinite (i0 ≫ P1.π A)]
    [Etale (i0 ≫ P1.π A)] {U' : Scheme.{0}} (p : U' ⟶ (openCompl i0).toScheme) [IsFinite p]
    [Etale p] [AlgebraicGeometry.IsIntegral U'] :
    Nonempty (ElemFibOfFiniteEtale K A i0 p) := by
  obtain ⟨a, ha, R, hG⟩ := hRS K A i0 p
  obtain ⟨c, hc, hG', hΓ⟩ := WeilConjectures.TraceFormula.Finiteness.exists_away_goodCompactification_etale i0 p hNF ha R hG
  have hc0 : c ≠ 0 := fun h ↦ hc (by rw [h, map_zero])
  have hac : a * c ≠ 0 := mul_ne_zero ha hc0
  let R' := R.away c hc
  have : IsNoetherianRing R'.A' := (IsLocalization.isNoetherianRing
    (Submonoid.powers (algebraMap A R.A' c)) (R.A'c c) inferInstance : IsNoetherianRing (R.A'c c))
  have := isIntegral_XB i0 p hac R'
  exact WeilConjectures.TraceFormula.Finiteness.nonempty_of_goodCompactification i0 p hNF hac R' hG' hΓ

end WeilConjectures.TraceFormula.Finiteness


