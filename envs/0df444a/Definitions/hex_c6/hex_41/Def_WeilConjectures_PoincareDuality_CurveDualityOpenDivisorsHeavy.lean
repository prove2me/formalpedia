-- Prove2me | Definitions.hex_c6.hex_41.Def_WeilConjectures_PoincareDuality_CurveDualityOpenDivisorsHeavy
-- name    : WeilConjectures_PoincareDuality_CurveDualityOpenDivisorsHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T03:22:27.275145+00:00
-- url     : https://prove2.me/theorems/c6415a3f-0f41-5e94-8a85-eacf2b54184a
-- title:
--   Divisors of functions restrict to the open subcurve
-- statement:
--   The divisor of $f$ restricted to $U$ is the divisor of $f$ seen on $U$ (`restrict_unitDiv`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_4e.hex_1a.Thm_WeilConjectures_Etale_ordAt_idChart
import Definitions.hex_49.hex_8a.Def_WeilConjectures_Etale_CurveGlobalHeavy
import Definitions.hex_c2.hex_05.Def_WeilConjectures_PoincareDuality_CurveDualityOpenDivisors

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Divisors of functions restrict to the open subcurve -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.CurveTrace.Twist

namespace WeilConjectures.PoincareDuality.OpenDivisors

set_option backward.isDefEq.respectTransparency.types false

section Points

variable {K : Type} [Field K] {X U : Scheme.{0}} (c : X ⟶ Spec (.of K))
  (j : U ⟶ X) [IsOpenImmersion j]

end Points

section Orders

variable {K : Type} [Field K] [IsAlgClosed K] {X U : Scheme.{0}} [IsIntegral X] [IsIntegral U]
  (c : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 c]
  (j : U ⟶ X) [IsOpenImmersion j]

variable [SmoothOfRelativeDimension 1 (j ≫ c)]

end Orders

section Divisor

variable {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}} [IsIntegral X] [CompactSpace X]
  (c : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 c]

theorem unitDiv_apply (f : X.functionFieldˣ) (u : Points c) :
    letI := ffAlg c
    unitDiv c f u = (placeOf c u).ord (f : X.functionField) := by
  letI := ffAlg c
  obtain ⟨V, hV, hu, -⟩ := exists_isAffineOpen_mem_and_subset (X := X)
    (x := u.val (default : Spec (.of K))) (U := ⊤) trivial
  haveI : Nonempty V := ⟨⟨_, hu⟩⟩
  rw [unitDiv, globalDivEquiv_apply, divMap_globalUnit c u hV hu f,
    WeilConjectures.Etale.ordAt_idChart c u hV hu (placeOf c u) (placeOf_spec c u) f]

variable {U : Scheme.{0}} [IsIntegral U] [CompactSpace U] (j : U ⟶ X)
  [IsOpenImmersion j] [SmoothOfRelativeDimension 1 (j ≫ c)]

theorem restrict_unitDiv (f : X.functionFieldˣ) :
    restrict c j (unitDiv c f) = unitDiv (j ≫ c) (Units.map (fieldIso j).toMonoidHom f) := by
  ext u
  change unitDiv c f (point c j u) = _
  rw [unitDiv_apply, unitDiv_apply]
  exact (ord_restrict c j u f).symm

end Divisor

end WeilConjectures.PoincareDuality.OpenDivisors


