-- Prove2me | Definitions.hex_be.hex_de.Def_WeilConjectures_CurveTrace_PerfectGaloisCompactComplexHeavy
-- name    : WeilConjectures_CurveTrace_PerfectGaloisCompactComplexHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T22:38:48.964878+00:00
-- url     : https://prove2.me/theorems/bede8ac4-c62a-5ba0-9d88-f74de2ed2249
-- title:
--   The regular sheaf of a finite étale map is finite locally constant
-- statement:
--   For $\pi:P\to X$ finite étale and $n\ne0$, $\pi_*\underline{\mathbb Z/n}$ is finite locally constant (`regularZMod_lcc`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.3 (tag 095B): pushforward along a finite étale morphism preserves (finite) locally constant sheaves, p. 100. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d8.hex_dc.Def_WeilConjectures_Etale_FiniteEtaleSplittingHeavy2
import Definitions.hex_b1.hex_22.Def_WeilConjectures_CurveTrace_PerfectGaloisCompactComplex

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The regular sheaf of a finite étale map is finite locally constant -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

namespace WeilConjectures.CurveTrace.GaloisPush

set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{0}} (P : X.Etale) (A : Ab.{1})

theorem regularZMod_lcc (n : ℕ) [NeZero n] [IsFinite P.hom] :
    IsFiniteLocallyConstant (regularSheaf P (zmodAb.{0} n)) := by
  have : AlgebraicGeometry.Etale P.hom := P.prop
  exact (isFiniteLocallyConstant_iso (regularSheafIso P (zmodAb.{0} n))).1
    (isFiniteLocallyConstant_pushforward_constant P.hom (zmodAb.{0} n))

end WeilConjectures.CurveTrace.GaloisPush


