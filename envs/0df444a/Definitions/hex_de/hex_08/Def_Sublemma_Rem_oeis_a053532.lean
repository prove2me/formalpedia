-- Prove2me | Definitions.hex_de.hex_08.Def_Sublemma_Rem_oeis_a053532
-- name    : Sublemma_Rem_oeis_a053532
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:57:53.115889+00:00
-- url     : https://prove2.me/theorems/de08b829-c052-5da4-851c-746b41258d56
-- title:
--   Helpers for oeis:a053532
-- statement:
--   Lean definitions for Sublemma.OEIS.oeis_a053532.
--
--   Source: https://oeis.org/A053532
-- source:
--   https://oeis.org/A053532

import Mathlib

set_option autoImplicit false

namespace Problem

open PowerSeries

noncomputable def Y : PowerSeries ℚ := mk fun n => (n.centralBinom:ℚ)/(4:ℚ)^n
noncomputable def P : PowerSeries ℚ := C (-1/12:ℚ)*X*(6+3*X+2*X^2)
noncomputable def E : PowerSeries ℚ := (exp ℚ).subst P
noncomputable def egf : PowerSeries ℚ := Y*E
noncomputable def a (n : ℕ) : ℚ := (Nat.factorial n:ℚ)*coeff n egf

end Problem


