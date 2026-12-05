-- Prove2me | Definitions.hex_22.hex_f2.Def_WeilConjectures_Etale_TraceFlatNormalization
-- name    : WeilConjectures_Etale_TraceFlatNormalization
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:08:24.781809+00:00
-- url     : https://prove2.me/theorems/22f2e5f3-938f-5ff2-b844-35155845f069
-- title:
--   The weight of a fibre point of a finite morphism
-- statement:
--   Let $f:X\to Y$ be a finite morphism of schemes (universe $0$). `fibreWeight f s t`: the weight of $t$ is the $K$-dimension of the local ring of the fibre $X\times_Y\operatorname{Spec}K$ at $t$, computed in a chosen affine model of the geometric fibre.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 6.2.4 and Proposition 6.2.5: trace for a weighted quasi-finite separated morphism; for $f$ finite with weights summing to $n$ over every geometric point, $F\to f_*f^*F\to F$ is multiplication by $n$, p. 272 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cc.hex_dd.Def_WeilConjectures_Etale_FiniteBaseChange
import Definitions.hex_6b.hex_ef.Def_WeilConjectures_Etale_TraceFlatFibreRank
import Definitions.hex_f2.hex_d6.Def_WeilConjectures_Etale_TraceFlatWeightedStalk

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The weight of a fibre point of a finite morphism -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits FiniteFields.Etale
open GrothendieckTopology

namespace WeilConjectures.Etale.TraceFlat

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]

/-- The length of the local ring of the geometric fibre at a fibre point. -/
def fibreWeight {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Y)
    (t : FibPt f s) : ℕ := by
  let h := exists_spec_model f s
  let ψ := h.choose_spec.choose
  let e := h.choose_spec.choose_spec.choose
  have he := h.choose_spec.choose_spec.choose_spec
  letI : Algebra K h.choose := ψ.hom.toAlgebra
  letI : Module.Finite K h.choose := he.1
  exact pointWeight (geometricFibrePoints f s ψ e he.2 t)

variable [Flat f]

end WeilConjectures.Etale.TraceFlat


