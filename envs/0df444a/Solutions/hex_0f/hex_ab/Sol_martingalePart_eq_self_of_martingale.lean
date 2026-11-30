-- Prove2me | solution 1 for martingalePart_eq_self_of_martingale
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:06:55.589464+00:00
-- url     : https://prove2.me/submissions/66154421-768c-42c0-87b3-a2e9feebf6c7

import Definitions.hex_ed.hex_2e.Def_SourceProof_e89d7a81b62dd1bc1d1675fa
import Definitions.hex_cf.hex_0e.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F006

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Doob-Meyer decomposition theorem

-/


open MeasureTheory Filter Order ProbabilityTheory Convexity
open scoped NNReal ENNReal Topology

section DenseMesh

end DenseMesh


theorem solution {ι Ω E : Type*} [Preorder ι] [LocallyFiniteOrderBot ι]
    [SuccOrder ι] {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {P : Measure Ω} {S : ι → Ω → E} {𝓕 : Filtration ι mΩ}
    (hS : Martingale S 𝓕 P) (t : ι) :
    martingalePart S 𝓕 P t =ᵐ[P] S t := by
  first
  | exact Prove2MeSourceProof.h_e89d7a81b62dd1bc1d1675fa
  | apply Prove2MeSourceProof.h_e89d7a81b62dd1bc1d1675fa <;> assumption
