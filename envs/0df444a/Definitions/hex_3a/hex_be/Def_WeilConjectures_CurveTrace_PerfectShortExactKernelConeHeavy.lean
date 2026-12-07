-- Prove2me | Definitions.hex_3a.hex_be.Def_WeilConjectures_CurveTrace_PerfectShortExactKernelConeHeavy
-- name    : WeilConjectures_CurveTrace_PerfectShortExactKernelConeHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:45:25.215913+00:00
-- url     : https://prove2.me/theorems/3abe8a9d-819b-5636-81c5-cbc82d72189b
-- title:
--   The cone comparison maps of a short exact sequence are quasi-isomorphisms
-- statement:
--   For a short exact sequence of complexes, the maps `shortExactQuotientConeMap` and `shortExactKernelConeMap` are quasi-isomorphisms.
--
--   **Formalization Note.** Companion file of `WeilConjectures_CurveTrace_PerfectShortExactKernelCone`: it holds the results of that file whose proofs use separately published theorems (imported as statements), so that the main file stays free of them.
-- source:
--   Standard (mapping cone of a short exact sequence of complexes); formulation of this project. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Theorems.hex_a1.hex_37.Thm_WeilConjectures_CurveTrace_mappingCone_mapOfHomotopy_quasiIso
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
import Definitions.hex_2c.hex_f5.Def_WeilConjectures_CurveTrace_PerfectShortExactKernelCone

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The cone comparison maps of a short exact sequence are quasi-isomorphisms -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex
namespace WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C : Type*} [Category* C] [Abelian C]
  (S : ShortComplex (CochainComplex C ℤ))

variable (hS : S.ShortExact)

include hS in
theorem shortExactQuotientConeMap_quasiIso : QuasiIso (shortExactQuotientConeMap S) := by
  have : QuasiIso (mappingCone.descShortComplex S) := mappingCone.quasiIso_descShortComplex hS
  unfold shortExactQuotientConeMap
  rw [mappingCone.map_eq_mapOfHomotopy]
  exact mappingCone_mapOfHomotopy_quasiIso _

include hS in
theorem shortExactKernelConeMap_quasiIso : QuasiIso (shortExactKernelConeMap S) := by
  have : QuasiIso (mappingCone.rotateHomotopyEquiv S.f).hom :=
    (mappingCone.rotateHomotopyEquiv S.f).quasiIso_hom
  have : QuasiIso (shortExactQuotientConeMap S) := shortExactQuotientConeMap_quasiIso S hS
  exact quasiIso_comp _ _

end WeilConjectures.CurveTrace


