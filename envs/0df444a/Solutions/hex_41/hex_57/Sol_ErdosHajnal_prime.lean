-- Prove2me | solution 1 for ErdosHajnal.prime
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-12-04T19:43:46.681477+00:00
-- url     : https://prove2.me/submissions/5fd96484-5dd4-41bc-b385-6126b846fa4c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_98.hex_b6.Def_TenChallenges_ErdosHajnal
import Definitions.hex_62.hex_ca.Def_ErdosHajnal_Prime
import Definitions.hex_5c.hex_25.Def_ErdosHajnal_Buildable
import Theorems.hex_3b.hex_b9.Thm_ErdosHajnal_atMostFive
import Theorems.hex_d0.hex_55.Thm_ErdosHajnal_eh_of_buildable
import Theorems.hex_ce.hex_7b.Thm_ErdosHajnal_prime_atLeastSix_nonbuildable

set_option autoImplicit false

open SimpleGraph
open ErdosHajnal

theorem solution {V : Type} [Fintype V] (G : SimpleGraph V) (h : IsPrimeGraph G) :
    ErdosHajnalConjectureFor G := by
  by_cases h5 : Fintype.card V ≤ 5
  · exact atMostFive G h5
  · by_cases hb : IsBuildable G ∧ IsBuildable Gᶜ
    · exact eh_of_buildable G hb.1 hb.2
    · exact prime_atLeastSix_nonbuildable G h (by omega) hb
