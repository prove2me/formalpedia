-- Prove2me | Definitions.hex_74.hex_05.Def_WeilConjectures_TraceFormula_FinitenessNoethGenericHeavy3
-- name    : WeilConjectures_TraceFormula_FinitenessNoethGenericHeavy3
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:35:05.644166+00:00
-- url     : https://prove2.me/theorems/74056605-7623-5fa2-a2f2-0db9366ae588
-- title:
--   Generic constancy for pushforwards from finite étale divisors
-- statement:
--   For $B$ a finitely generated domain over a perfect field, $i:Z\to\mathbb P^1_B$ closed and finite étale over $B$, and $H$ constructible torsion on $Z$: `AwayLcc` $(i_*H)$ (`awayLcc_pushforward`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_74.hex_5b.Thm_WeilConjectures_TraceFormula_Finiteness_exists_away_lcc_pushforward_finiteEtale
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy
import Definitions.hex_33.hex_a1.Def_WeilConjectures_P1Proper_N18FiniteHeavy
import Definitions.hex_76.hex_a1.Def_WeilConjectures_TraceFormula_FinitenessNoethGeneric

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Generic constancy for pushforwards from finite étale divisors -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.JShriek
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency.types false

theorem awayLcc_pushforward (K : Type) [Field K] [PerfectField K] {B : Type} [CommRing B]
    [IsDomain B] [Algebra K B] [Algebra.FiniteType K B] {Z : Scheme.{0}} (i : Z ⟶ P1 B)
    [IsClosedImmersion i] [IsFinite (i ≫ P1.π B)] [AlgebraicGeometry.Etale (i ≫ P1.π B)]
    {H : SmallEtaleAbelianSheaf Z} (hH : IsConstructibleTorsion H) :
    AwayLcc ((smallEtalePushforward i).obj H) := by
  obtain ⟨b, hb, h⟩ := WeilConjectures.TraceFormula.Finiteness.exists_away_lcc_pushforward_finiteEtale K (i ≫ P1.π B) hH
  refine ⟨b, hb, fun q ↦ ?_⟩
  cases q with
  | zero =>
    exact (isFiniteLocallyConstant_iso ((smallEtalePullback (ιAway b)).mapIso
      ((higherDirectImageZeroIso _).app _ ≪≫ (smallEtalePushforwardComp i _).app H))).mpr h
  | succ m =>
    exact isFiniteLocallyConstant_of_isZero ((smallEtalePullback _).map_isZero
      (WeilConjectures.P1Proper.N18.isZero_higherDirectImage_pushforward_finite i _ H m))

end WeilConjectures.TraceFormula.Finiteness


