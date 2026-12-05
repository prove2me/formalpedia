-- Prove2me | Definitions.hex_8f.hex_f3.Def_WeilConjectures_PoincareDuality_TraceFKChartNormMuPoint
-- name    : WeilConjectures_PoincareDuality_TraceFKChartNormMuPoint
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T08:59:31.684775+00:00
-- url     : https://prove2.me/theorems/8ff305ac-ddea-5948-9249-e58c7d7de6a8
-- title:
--   Evaluation of μ_n at a geometric point
-- statement:
--   `chartMuPointEval s n`: the stalk of $\mu_n$ at $s$, as $n$-th roots of unity in $K$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement
import Definitions.hex_15.hex_44.Def_FiniteFields_Etale_StratificationComplement
import Definitions.hex_d8.hex_9e.Def_WeilConjectures_Etale_ConstructibleTorsionBasic
import Definitions.hex_51.hex_b7.Def_WeilConjectures_Etale_GmPushforwardComparisonRootsOfUnity
import Definitions.hex_b9.hex_0d.Def_WeilConjectures_Etale_HenselNoethStrict
import Definitions.hex_4f.hex_d0.Def_WeilConjectures_Etale_OShMap
import Definitions.hex_97.hex_8b.Def_WeilConjectures_Etale_StalkPullbackUnit
import Definitions.hex_8c.hex_24.Def_WeilConjectures_HigherDirectImage_SpBasic
import Definitions.hex_96.hex_93.Def_WeilConjectures_HigherDirectImage_SpConst
import Definitions.hex_ca.hex_44.Def_WeilConjectures_HigherDirectImage_SpLift
import Definitions.hex_35.hex_f2.Def_WeilConjectures_HigherDirectImage_SpOSh
import Definitions.hex_27.hex_d7.Def_WeilConjectures_HigherDirectImage_SpSection
import Definitions.hex_97.hex_61.Def_WeilConjectures_PoincareDuality_TraceFKChartNormGmPoint
import Definitions.hex_cf.hex_29.Def_WeilConjectures_PoincareDuality_TraceFKChartNormPointEval

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Evaluation of μ_n at a geometric point -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale


namespace WeilConjectures.PoincareDuality.TraceFK

variable {k K : Type} [Field k] [Field K] [IsSepClosed K] {Y : Scheme.{0}}
  (s : Spec (.of K) ⟶ Y)

/-- The stalk of `μ_n` at `s`, evaluated in `K^×`. -/
def chartMuPointEval (n : ℕ) :
    (Scheme.pointSmallEtale s).sheafFiber.obj (mu Y n) ⟶ unitsAb.obj (.of K) :=
  (Scheme.pointSmallEtale s).sheafFiber.map (kernel.ι (n • 𝟙 (Gm Y))) ≫ chartGmPointEval s

end WeilConjectures.PoincareDuality.TraceFK


