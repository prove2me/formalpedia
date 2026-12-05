-- Prove2me | Definitions.hex_26.hex_dd.Def_WeilConjectures_Etale_TraceFlatWeightedStalkHeavy
-- name    : WeilConjectures_Etale_TraceFlatWeightedStalkHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:28:52.899703+00:00
-- url     : https://prove2.me/theorems/26dd5f24-395f-5c05-b8ba-a0077dc23f5a
-- title:
--   The unit followed by a weighted stalk trace is multiplication by the total weight
-- statement:
--   For finite $f$, the stalk at $s$ of the unit $F\to f_*f^{*}F$ followed by the weighted stalk trace with weights $w$ is multiplication by $\sum_tw(t)$ (`unit_weightedStalkTrace`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 6.2.4 and Proposition 6.2.5: trace for a weighted quasi-finite separated morphism; for $f$ finite with weights summing to $n$ over every geometric point, $F\to f_*f^*F\to F$ is multiplication by $n$, p. 272 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_fc.hex_01.Thm_WeilConjectures_Etale_TraceFlat_unit_traceComponent

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The unit followed by a weighted stalk trace is multiplication by the total weight -/

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
  {K : Type u} [Field K] [IsAlgClosed K]

variable (s : Spec (.of K) ⟶ Y)

variable [IsFinite f]

theorem unit_weightedStalkTrace (F : SmallEtaleAbelianSheaf Y) (w : FibPt f s → ℕ) :
    (Scheme.pointSmallEtale s).sheafFiber.map
      ((smallEtalePullbackPushforwardAdjunction f).unit.app F) ≫
      weightedStalkTrace f s F w = (∑ᶠ t, w t) • 𝟙 _ := by
  classical
  let : Finite (FibPt f s) := fibPt_finite
  let : Fintype (FibPt f s) := Fintype.ofFinite _
  rw [weightedStalkTrace, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Preadditive.comp_sum]
  simp_rw [Preadditive.comp_nsmul, unit_traceComponent]
  exact (Finset.sum_smul (s := Finset.univ) (f := w)).symm

end WeilConjectures.Etale.TraceFlat


