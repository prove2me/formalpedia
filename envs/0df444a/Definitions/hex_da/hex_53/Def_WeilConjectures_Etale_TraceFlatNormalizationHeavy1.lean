-- Prove2me | Definitions.hex_da.hex_53.Def_WeilConjectures_Etale_TraceFlatNormalizationHeavy1
-- name    : WeilConjectures_Etale_TraceFlatNormalizationHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:26:43.786153+00:00
-- url     : https://prove2.me/theorems/da530e3c-5016-589f-a448-f1ba4fa7c815
-- title:
--   Fibre weights of a finite flat morphism sum to its rank
-- statement:
--   For $f$ finite flat and a geometric point $s$ with algebraically closed field, the fibre weights over $s$ sum to the rank of $f$ at the image of $s$ (`finsum_fibreWeight`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 6.2.4 and Proposition 6.2.5: trace for a weighted quasi-finite separated morphism; for $f$ finite with weights summing to $n$ over every geometric point, $F\to f_*f^*F\to F$ is multiplication by $n$, p. 272 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_8a.hex_5e.Thm_WeilConjectures_Etale_TraceFlat_finsum_geometricFibreWeight_of_spec
import Definitions.hex_22.hex_f2.Def_WeilConjectures_Etale_TraceFlatNormalization

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Fibre weights of a finite flat morphism sum to its rank -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits FiniteFields.Etale
open GrothendieckTopology

namespace WeilConjectures.Etale.TraceFlat

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]

variable [Flat f]

theorem finsum_fibreWeight {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Y) :
    (∑ᶠ t, fibreWeight f s t) = f.finrank (s default) := by
  let h := exists_spec_model f s
  let he := h.choose_spec.choose_spec.choose_spec
  exact finsum_geometricFibreWeight_of_spec f s _ he.1 _ he.2

end WeilConjectures.Etale.TraceFlat


