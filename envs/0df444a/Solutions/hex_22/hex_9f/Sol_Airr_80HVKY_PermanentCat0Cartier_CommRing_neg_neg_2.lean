-- Prove2me | solution 2 for Airr_80HVKY.PermanentCat0Cartier.CommRing.neg_neg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:27:40.543932+00:00
-- url     : https://prove2.me/submissions/4870ea38-923d-4583-8cc3-a566bf273591

import Definitions.hex_fd.hex_38.Def_PermanentCat0Cartier_80HVKY
import Theorems.hex_54.hex_49.Thm_Airr_80HVKY_PermanentCat0Cartier_CommRing_add_zero

open Airr_80HVKY.PermanentCat0Cartier Airr_80HVKY.PermanentCat0Cartier.CommRing Airr_80HVKY PermanentCat0Cartier CommRing

theorem solution {R : Type} (K : CommRing R) (a : R) : K.neg (K.neg a) = a := by
  have h : K.add (K.neg a) (K.neg (K.neg a)) = K.zero := K.add_neg (K.neg a)
  have h2 := congrArg (fun z => K.add a z) h
  rw [← K.add_assoc, K.add_neg, K.zero_add, K.add_zero] at h2
  exact h2
