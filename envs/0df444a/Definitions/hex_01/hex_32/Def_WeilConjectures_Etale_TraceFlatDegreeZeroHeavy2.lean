-- Prove2me | Definitions.hex_01.hex_32.Def_WeilConjectures_Etale_TraceFlatDegreeZeroHeavy2
-- name    : WeilConjectures_Etale_TraceFlatDegreeZeroHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:33:50.65067+00:00
-- url     : https://prove2.me/theorems/0132d909-c424-51e1-813c-2b2f950ecb0d
-- title:
--   The trace of a finite flat morphism of finite presentation
-- statement:
--   For $f:X\to Y$ finite, flat and of finite presentation, `finiteFlatTrace f` is the trace data obtained by gluing local trace sections (which exist for all sheaves). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, Théorème 6.2.3: trace morphism $\mathrm{Tr}_f:f_!f^*F\to F$ for quasi-finite separated flat morphisms of finite presentation, functorial, compatible with base change and composition, p. 270 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_18.hex_9f.Thm_WeilConjectures_Etale_TraceFlat_locallyRealizesTrace_finiteFlat
import Definitions.hex_55.hex_84.Def_WeilConjectures_Etale_TraceFlatNaturalityHeavy
import Definitions.hex_a7.hex_fe.Def_WeilConjectures_Etale_TraceFlatNormalizationHeavy2
import Definitions.hex_d1.hex_40.Def_WeilConjectures_Etale_TraceFlatDegreeZero

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The trace of a finite flat morphism of finite presentation -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open scoped AlgebraicGeometry

set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Etale.TraceFlat

/-- The trace data of a finite flat morphism of finite presentation. -/
def finiteFlatTrace {X Y : Scheme.{0}} (f : X ⟶ Y)
    [IsFinite f] [Flat f] [LocallyOfFinitePresentation f] :
    FiniteTrace f := by
  let h (F : SmallEtaleAbelianSheaf Y) : LocallyRealizesTrace f F :=
    WeilConjectures.Etale.TraceFlat.locallyRealizesTrace_finiteFlat f F
  refine ⟨traceNatOfLocal f h, ?_⟩
  intro δ hδ F
  exact rank_of_stalk_formula f F (traceOfLocal f F (h F))
    (fun y ↦ traceOfLocal_stalk f F (h F) (algPt Y y)) δ hδ

end WeilConjectures.Etale.TraceFlat


