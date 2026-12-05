-- Prove2me | Definitions.hex_f1.hex_bc.Def_WeilConjectures_TraceFormula_AdditivityCompactSheafHeavy4
-- name    : WeilConjectures_TraceFormula_AdditivityCompactSheafHeavy4
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:10:29.362823+00:00
-- url     : https://prove2.me/theorems/f1bc2586-1150-5ab3-9e81-e5ba0fa4cd30
-- title:
--   Fibre vanishing kills the closed part of the higher direct images
-- statement:
--   Under `ShriekFibreVanish p L G'`, the pullback of $\mathrm{Fq}\;q\;G'$ to $T$ is zero for every $q$ (`isZero_pullback_Fq`), since its stalks are those of $R^qp_*$ at the geometric points of $T$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_83.hex_b9.Thm_WeilConjectures_TraceFormula_Additivity_isZero_of_geomPt_fibers
import Definitions.hex_df.hex_cc.Def_WeilConjectures_TraceFormula_AdditivityCompactSheafHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Fibre vanishing kills the closed part of the higher direct images -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite Abelian

namespace WeilConjectures.TraceFormula.Additivity

open WeilConjectures.Etale WeilConjectures.CurveTrace WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false

section Setup

variable {X X' : Scheme.{0}} (p : X' ⟶ X) (L : LocClosed X)

variable {p L} in

lemma isZero_pullback_Fq {G' : SmallEtaleAbelianSheaf (pullback L.j (bcZ L p))}
    (h : ShriekFibreVanish p L G') (q : ℕ) :
    IsZero ((smallEtalePullback L.k).obj (Fq p L q G')) := by
  apply WeilConjectures.TraceFormula.Additivity.isZero_of_geomPt_fibers
  intro t
  let z := geomPt L.T t ≫ L.k
  have := isIso_sheafFiber_counit L.iZ z (Fq p L q G')
  refine (h q t).of_iso ?_
  exact ((sheafFiberPullbackIso L.k (geomPt L.T t)).app (Fq p L q G')).symm ≪≫
    (asIso ((Scheme.pointSmallEtale z).sheafFiber (A := Ab.{1}).map
      ((smallEtalePullbackPushforwardAdjunction L.iZ).counit.app (Fq p L q G')))).symm ≪≫
    ((sheafFiberPullbackIso L.iZ z).app _).symm ≪≫
    ((Scheme.pointSmallEtale (z ≫ L.iZ)).sheafFiber (A := Ab.{1})).mapIso
      (higherDirectImageShriekIso p L q G').symm

end Setup

end WeilConjectures.TraceFormula.Additivity


