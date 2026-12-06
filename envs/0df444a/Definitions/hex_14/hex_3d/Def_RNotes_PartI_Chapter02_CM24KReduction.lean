-- Prove2me | Definitions.hex_14.hex_3d.Def_RNotes_PartI_Chapter02_CM24KReduction
-- name    : RNotes_PartI_Chapter02_CM24KReduction
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T05:01:00.981484+00:00
-- url     : https://prove2.me/theorems/143d92b6-7f51-5af4-8ed1-8ff0cb4d7af5
-- title:
--   Lost Notebook formalization support module PartI.Chapter02.CM24KReduction
-- statement:
--   Support module `RNotes.PartI.Chapter02.CM24KReduction` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 10 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter02.CM24KReduction of the rnote repository at 10f18208.

import Definitions.hex_0f.hex_47.Def_RNotes_PartI_Chapter02_CM24Core
import Definitions.hex_d9.hex_6c.Def_RNotes_PartI_Chapter02_CM24Values
import Definitions.hex_22.hex_98.Def_RNotes_PartI_Chapter02_CM24HeckeAlgebra
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# K value reduction machinery for Entry 2.4.2-2.4.4

This file provides the reduction machinery for proving K value equalities
using modular polynomial roots and uniqueness arguments.

Key components:
1. p3, m11, m13: The modular polynomials for levels 3, 11, 13
2. K9_value_of_unique_root: Reduction for Entry 2.4.2
3. K11_value_of_trace_unique: Reduction for Entry 2.4.3
4. K13_value_of_trace_unique: Reduction for Entry 2.4.4
-/

namespace RNotes.PartI.Chapter02.CM24KReduction

open RNotes.PartI.Chapter02

local notation "K" => AlgebraicReciprocity.K

/-- The K values at the CM points. -/
noncomputable def k9 : ℝ := K (Real.sqrt (9/5))
noncomputable def k11 : ℝ := K (Real.sqrt (11/5))
noncomputable def k13 : ℝ := K (Real.sqrt (13/5))

/-- The modular polynomial p3 for level 3. -/
noncomputable def p3 (y : ℝ) : ℝ :=
  let s := Real.sqrt (5 : ℝ)
  y^4 + (1030 * s - 2250) * y^3 + (22500 * s - 51750) * y^2 +
    (128750 * s - 281250) * y + 15625

/-- The Fricke trace. -/
noncomputable def trace (x : ℝ) : ℝ := -(x + 125 / x)

/-- The m11 polynomial (quadratic factor). -/
noncomputable def m11 (z : ℝ) : ℝ := z^2 + 125 * z + 1375

/-- The m13 polynomial (quartic factor). -/
noncomputable def m13 (z : ℝ) : ℝ :=
  z^4 - 24900 * z^3 - 5310000 * z^2 - 218750000 * z - 4281250000

/-- A uniquely selected p3 root is equal to the target K9. -/
theorem K9_value_of_unique_root
    (hactual : p3 (-k9) = 0)
    (hcand : p3 (-Entry_2_4_2.K9) = 0)
    (hunique : ∀ x y : ℝ, -74 < x → x < -73 →
        -74 < y → y < -73 → p3 x = 0 → p3 y = 0 → x = y)
    (hactualI : -74 < -k9 ∧ -k9 < -73)
    (hcandI : -74 < -Entry_2_4_2.K9 ∧ -Entry_2_4_2.K9 < -73) :
    K (Real.sqrt (9/5)) = Entry_2_4_2.K9 := by
  have h := hunique (-k9) (-Entry_2_4_2.K9)
    hactualI.1 hactualI.2 hcandI.1 hcandI.2 hactual hcand
  dsimp [k9] at h
  exact neg_injective h

/-- At level 11 a trace root is isolated on (-113, -112). -/
theorem K11_value_of_trace_unique
    (hactual : m11 (trace k11) = 0)
    (hcand : m11 (trace (Entry_2_4_3.A1sq^3)) = 0)
    (hunique : ∀ x y : ℝ, -113 < x → x < -112 →
        -113 < y → y < -112 → m11 x = 0 → m11 y = 0 → x = y)
    (hactualI : -113 < trace k11 ∧ trace k11 < -112)
    (hcandI : -113 < trace (Entry_2_4_3.A1sq^3) ∧
        trace (Entry_2_4_3.A1sq^3) < -112)
    (hactualB : 12 < k11)
    (hcandB : 12 < Entry_2_4_3.A1sq^3) :
    K (Real.sqrt (11/5)) = Entry_2_4_3.A1sq^3 := by
  have ht := hunique (trace k11) (trace (Entry_2_4_3.A1sq^3))
    hactualI.1 hactualI.2 hcandI.1 hcandI.2 hactual hcand
  have hi : k11 = Entry_2_4_3.A1sq^3 := by
    apply CM24HeckeAlgebra.trace_injective hactualB hcandB
    exact neg_injective ht
  dsimp [k11] at hi
  exact hi

/-- The level-13 fourth-degree factor requires its selected local root. -/
theorem K13_value_of_trace_unique
    (hactual : m13 (trace k13) = 0)
    (hcand : m13 (trace (Entry_2_4_4.A1sq^3)) = 0)
    (hunique : ∀ x y : ℝ, -166 < x → x < -165 →
        -166 < y → y < -165 → m13 x = 0 → m13 y = 0 → x = y)
    (hactualI : -166 < trace k13 ∧ trace k13 < -165)
    (hcandI : -166 < trace (Entry_2_4_4.A1sq^3) ∧
        trace (Entry_2_4_4.A1sq^3) < -165)
    (hactualB : 12 < k13)
    (hcandB : 12 < Entry_2_4_4.A1sq^3) :
    K (Real.sqrt (13/5)) = Entry_2_4_4.A1sq^3 := by
  have ht := hunique (trace k13) (trace (Entry_2_4_4.A1sq^3))
    hactualI.1 hactualI.2 hcandI.1 hcandI.2 hactual hcand
  have hi : k13 = Entry_2_4_4.A1sq^3 := by
    apply CM24HeckeAlgebra.trace_injective hactualB hcandB
    exact neg_injective ht
  dsimp [k13] at hi
  exact hi

end RNotes.PartI.Chapter02.CM24KReduction


