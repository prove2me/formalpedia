-- Prove2me | solution 1 for XiaoAffineDiag.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:06:45.965432+00:00
-- url     : https://prove2.me/submissions/f758dd8b-4788-4d42-9003-270ac2fbd186

import Mathlib
import Definitions.hex_e2.hex_ea.Def_XiaoAffineDiag_PauliString
import Definitions.hex_25.hex_c8.Def_XiaoAffineDiag_cliffordLevel
import Definitions.hex_a9.hex_64.Def_XiaoAffineDiag_adGroup
import Theorems.hex_20.hex_b8.Thm_XiaoAffineDiag_proposition_5

open Matrix

open XiaoAffineDiag

theorem solution (n ℓ : ℕ) (hℓ : 2 ≤ ℓ) (U : UG n) (hU : U ∈ adGroup n ℓ) (P : UG n)
    (hP : P ∈ pauliGroup n) :
    U * P * U⁻¹ ∈ xdLevel n (ℓ - 1) :=
  (proposition_5 n ℓ hℓ).1 U hU P hP
