-- Prove2me | solution 1 for BookProof.ChapterA3j.chir_mgamma_anticomm
-- status  : ACCEPTED   (prove)
-- author  : @miao
-- created : 2026-10-06T16:07:39.231402+00:00
-- url     : https://prove2.me/submissions/273ba06f-190f-4ca8-a885-72e9cc875a5f

import Mathlib
import Definitions.hex_51.hex_6a.Def_ChapterA3j
import Definitions.hex_be.hex_a5.Def_ChapterA3

open Matrix
open BookProof.ChapterA3
open BookProof.ChapterA3j

private theorem chir_mgamma_anticomm_local (μ : Fin 4) :
    chir * mgamma μ = -(mgamma μ * chir) := by
  have hz : mgamma5Z * mgammaZ μ = -(mgammaZ μ * mgamma5Z) := by
    fin_cases μ <;> decide
  change ((Int.castRingHom ℂ).mapMatrix mgamma5Z) *
      ((Int.castRingHom ℂ).mapMatrix (mgammaZ μ)) =
        -(((Int.castRingHom ℂ).mapMatrix (mgammaZ μ)) *
          ((Int.castRingHom ℂ).mapMatrix mgamma5Z))
  simpa only [map_mul, map_neg] using
    congrArg ((Int.castRingHom ℂ).mapMatrix) hz

theorem solution (μ : Fin 4) : chir * mgamma μ = -(mgamma μ * chir) := by
  exact chir_mgamma_anticomm_local μ

#print axioms solution
