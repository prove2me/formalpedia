-- Prove2me | solution 2 for Airr_80HVKY.PermanentCat0Cartier.CommRing.neg_mul_neg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:28:14.198471+00:00
-- url     : https://prove2.me/submissions/c7f149a4-9591-4c5b-a71d-5baccfd42dc2

import Definitions.hex_fd.hex_38.Def_PermanentCat0Cartier_80HVKY
import Theorems.hex_5a.hex_b2.Thm_Airr_80HVKY_PermanentCat0Cartier_CommRing_mul_neg
import Theorems.hex_9a.hex_d5.Thm_Airr_80HVKY_PermanentCat0Cartier_CommRing_neg_mul
import Theorems.hex_22.hex_9f.Thm_Airr_80HVKY_PermanentCat0Cartier_CommRing_neg_neg

open Airr_80HVKY.PermanentCat0Cartier Airr_80HVKY.PermanentCat0Cartier.CommRing Airr_80HVKY PermanentCat0Cartier CommRing

theorem solution {R : Type} (K : CommRing R) (a b : R) :
    K.mul (K.neg a) (K.neg b) = K.mul a b := by
  rw [K.neg_mul, K.mul_neg, K.neg_neg]
