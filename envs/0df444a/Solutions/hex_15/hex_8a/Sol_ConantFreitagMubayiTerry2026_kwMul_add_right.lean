-- Prove2me | solution 1 for ConantFreitagMubayiTerry2026.kwMul_add_right
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:08:10.323568+00:00
-- url     : https://prove2.me/submissions/decc128d-a6bb-4244-af8d-a2630f237cae

import Definitions.hex_30.hex_5e.Def_ConantFreitagMubayiTerry2026_Defs
import Mathlib

namespace ConantFreitagMubayiTerry2026

open scoped BigOperators

theorem kwMul_add_right' {F : Type} [Field F] [CharP F 2] {t : ℕ} (K : Fin t → Subfield F)
    (ω : Fin t → F) (x y y' : F) : kwMul K ω x (y + y') = kwMul K ω x y + kwMul K ω x y' := by
  have h2 : (y + y') ^ 2 = y ^ 2 + y' ^ 2 := CharTwo.add_sq y y'
  simp only [kwMul, h2, mul_add, add_mul, map_add, Subfield.coe_add, Finset.sum_add_distrib]
  ring

end ConantFreitagMubayiTerry2026

open ConantFreitagMubayiTerry2026
open scoped BigOperators

theorem solution {F : Type} [Field F] [CharP F 2] {t : ℕ} (K : Fin t → Subfield F)
    (ω : Fin t → F) (x y y' : F) : kwMul K ω x (y + y') = kwMul K ω x y + kwMul K ω x y' :=
  kwMul_add_right' K ω x y y'
