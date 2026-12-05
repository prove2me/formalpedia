-- Prove2me | Definitions.hex_d2.hex_d3.Def_WeilConjectures_PoincareDuality_FundSuccOneNbhd
-- name    : WeilConjectures_PoincareDuality_FundSuccOneNbhd
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:45:41.082364+00:00
-- url     : https://prove2.me/theorems/d2d3271d-fde7-53c6-a97a-df52e822420a
-- title:
--   Support of a sheaf
-- statement:
--   `support M`: the points where the stalk of $M$ is nonzero; `stalkEquivOfLC`: stalks of a sheaf which is locally constant after pullback.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_18.hex_ac.Def_WeilConjectures_CurveTrace_PerfectFiniteSupport
import Definitions.hex_e2.hex_52.Def_WeilConjectures_CurveTrace_PerfectGlobalDerivedCohomology
import Definitions.hex_8b.hex_13.Def_WeilConjectures_CurveTrace_PerfectPointGlobalSections
import Definitions.hex_8e.hex_47.Def_WeilConjectures_TraceFormula_AdditivityCompactSheaf

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Support of a sheaf -/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Topology
open WeilConjectures.Etale TopologicalSpace

namespace WeilConjectures.PoincareDuality.FundSuccOneNbhd

variable {S : Scheme.{0}}

/-- The points of `S` at which the stalk of `M` is nonzero. -/
def support (M : SmallEtaleAbelianSheaf S) : Set S :=
  {t | ¬ IsZero ((sf (Scheme.pointSmallEtale (geomPt S t))).obj M)}

/-- Stalks of a sheaf whose pullback is locally constant. -/
def stalkEquivOfLC {W : Scheme.{0}} (q : W ⟶ S) {G : SmallEtaleAbelianSheaf S} {E : Ab.{1}}
    (e : (smallEtalePullback q).obj G ≅ LocConstU.LC (X := W) E) {Ω : Type} [Field Ω]
    [IsSepClosed Ω] (l : Spec (.of Ω) ⟶ W) :
    ToType ((sf (Scheme.pointSmallEtale (l ≫ q))).obj G) ≃+ ToType E :=
  ((sheafFiberPullbackIso q l).app G ≪≫ (Embed.stk l).mapIso e).addCommGroupIsoToAddEquiv.trans
    (Embed.evLCEquiv E l)

end WeilConjectures.PoincareDuality.FundSuccOneNbhd


