-- Prove2me | Definitions.hex_49.hex_33.Def_WeilConjectures_CurveTrace_PerfectDescendedFrameConditionsHeavy2
-- name    : WeilConjectures_CurveTrace_PerfectDescendedFrameConditionsHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T10:12:02.979161+00:00
-- url     : https://prove2.me/theorems/4933ca98-6de1-50e8-8fee-f82950c1337b
-- title:
--   The regular coefficient sheaf is constructible
-- statement:
--   For $X$ proper and smooth of relative dimension $1$ over a field, the coefficient sheaf of a finite frame cover over an open is constructible torsion (`constructible_over_field`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 73.1 (tag 03S8): $j_!\underline M$ is constructible for $j$ étale between quasi-compact quasi-separated schemes and $M$ finite, p. 122. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_59.hex_cb.Def_WeilConjectures_CurveTrace_PerfectFrameShriekFibres
import Definitions.hex_c9.hex_ba.Def_WeilConjectures_CurveTrace_PerfectPullbackGroupFibres
import Definitions.hex_be.hex_de.Def_WeilConjectures_CurveTrace_PerfectGaloisCompactComplexHeavy
import Definitions.hex_ae.hex_71.Def_WeilConjectures_Etale_ConstructibleTorsionStratificationComplement

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The regular coefficient sheaf is constructible -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.FrameShriek

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} (U : X.Opens) {L : SmallEtaleAbelianSheaf U.toScheme}
  {M : Type} [AddCommGroup M] [Finite M] (R : FiniteFrameCover L M) (n : ℕ) [NeZero n]

theorem constructible_over_field {k : Type} [Field k]
    (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c] :
    IsConstructibleTorsion (coefficients U R n) := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian c
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace c
  let : IsNoetherian X := ⟨⟩
  let : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated c
  let : IsFinite R.P.hom := R.finite_projection
  exact isConstructibleTorsion_shriek_opens U (TopologicalSpace.NoetherianSpace.isCompact _)
    (GaloisPush.regularZMod_lcc R.P n)

variable {Y : Scheme.{0}} (f : Y ⟶ X)
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Y)

attribute [local instance] fibre_additive

end WeilConjectures.CurveTrace.FrameShriek


