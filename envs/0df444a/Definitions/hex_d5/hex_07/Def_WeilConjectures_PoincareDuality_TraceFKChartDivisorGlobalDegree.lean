-- Prove2me | Definitions.hex_d5.hex_07.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorGlobalDegree
-- name    : WeilConjectures_PoincareDuality_TraceFKChartDivisorGlobalDegree
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T14:50:18.03573+00:00
-- url     : https://prove2.me/theorems/d5071e78-af8f-5526-b15f-d12767b67dd5
-- title:
--   Base change of the terminal object
-- statement:
--   The base change of the terminal étale object of $Y$ is the terminal étale object of $X$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_51.hex_ae.Def_WeilConjectures_CurveSetup
import Definitions.hex_b9.hex_ea.Def_WeilConjectures_Etale_CurvePic
import Definitions.hex_16.hex_3a.Def_WeilConjectures_Etale_CurveRatFunc
import Definitions.hex_18.hex_d9.Def_WeilConjectures_HigherDirectImage_CurveMVPullback
import Definitions.hex_64.hex_23.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorFibreEquiv
import Definitions.hex_b2.hex_49.Def_WeilConjectures_ProjectiveProper

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Base change of the terminal object -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
open WeilConjectures.HigherDirectImage.Curve (bcTopIsTerminal)

namespace WeilConjectures.PoincareDuality.TraceFK

section Degree

variable {k : Type} [Field k] [IsAlgClosed k] {X : Scheme.{0}} [IsIntegral X]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c] [CompactSpace X]

end Degree

section Push

variable {k : Type} [Field k] [IsAlgClosed k] {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
  (cX : X ⟶ Spec (.of k)) (cY : Y ⟶ Spec (.of k)) (hf : f ≫ cY = cX)
  [IsIntegral X] [IsIntegral Y] [SmoothOfRelativeDimension 1 cX]
  [SmoothOfRelativeDimension 1 cY]

/-- The base change of the terminal étale object of `Y` is that of `X`. -/
private abbrev chartDivisorTerminalIso :
    (smallEtaleBaseChange f).obj (termObj Y) ≅ termObj X :=
  (bcTopIsTerminal f).uniqueUpToIso (termIsTerminal X)

end Push

end WeilConjectures.PoincareDuality.TraceFK


