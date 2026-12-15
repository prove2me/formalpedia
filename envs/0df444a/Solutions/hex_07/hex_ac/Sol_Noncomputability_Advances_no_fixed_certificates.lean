-- Prove2me | solution 1 for Noncomputability.Advances.no_fixed_certificates
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-14T07:15:30.803978+00:00
-- url     : https://prove2.me/submissions/d2b1755a-fa45-4c28-90c3-d67d839f1b5c

import Definitions.hex_66.hex_80.Def_NCInterfaces
import Theorems.hex_c4.hex_15.Thm_Noncomputability_Advances_certificates_from_constructions
import Theorems.hex_57.hex_89.Thm_Noncomputability_hard_tests
import Theorems.hex_1c.hex_0c.Thm_Noncomputability_entropy_construction



open Noncomputability Noncomputability.Advances

theorem solution (b : ℚ) (hb : 0 < b) (hb' : b < 1) :
    ¬ RecognizesBase (fun x => x ≤ (b : ℝ)) :=
  (Noncomputability.Advances.certificates_from_constructions hard_tests entropy_construction).2.1 b hb hb'
