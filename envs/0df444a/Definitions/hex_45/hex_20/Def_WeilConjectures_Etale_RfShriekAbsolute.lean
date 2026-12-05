-- Prove2me | Definitions.hex_45.hex_20.Def_WeilConjectures_Etale_RfShriekAbsolute
-- name    : WeilConjectures_Etale_RfShriekAbsolute
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T00:01:34.710079+00:00
-- url     : https://prove2.me/theorems/45204660-2e67-5591-ab9f-4be3b3e06d42
-- title:
--   Extension by zero preserves finite limits
-- statement:
--   For an étale $j:U\to P$, $j_!$ on abelian étale sheaves preserves finite limits (`preservesFiniteLimits_shriek`).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 70.3 (tag 03S5): for $j:U\to X$ étale, $(j_!F)_{\bar x}=\bigoplus_{j(\bar u)=\bar x}F_{\bar u}$, p. 114. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_69.hex_77.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexShriekConstructible
import Definitions.hex_d8.hex_31.Def_WeilConjectures_Etale_DimClosure
import Definitions.hex_7a.hex_9a.Def_WeilConjectures_Etale_RfShriekField
import Definitions.hex_87.hex_6d.Def_WeilConjectures_TraceFormula_AdditivityRestLoc
import Definitions.hex_65.hex_eb.Def_WeilConjectures_TraceFormula_CorollaryNoetherProjPts
import Definitions.hex_9e.hex_f1.Def_WeilConjectures_TraceFormula_CorollaryPNHcGeom
import Definitions.hex_a2.hex_0e.Def_WeilConjectures_TraceFormula_CorollaryRqMain

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Extension by zero preserves finite limits -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

universe u

namespace WeilConjectures.Etale.RfShriek

open WeilConjectures.Etale

section Devissage

variable {U P : Scheme.{u}} (j : U ⟶ P) [Etale j]

lemma preservesFiniteLimits_shriek : PreservesFiniteLimits (shriek j) :=
  preservesFiniteLimits_of_natIso ((shriekShAdj j).leftAdjointUniq (shriekAdj j))

end Devissage

section Absolute

variable {K : Type} [Field K] [IsAlgClosed K] {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
  (g : P ⟶ Spec (.of K)) [IsProper g]

end Absolute

end WeilConjectures.Etale.RfShriek


