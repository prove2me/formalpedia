-- Prove2me | solution 1 for Noncomputability.Advances.sharp_uniform_error
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-14T07:15:38.83925+00:00
-- url     : https://prove2.me/submissions/6a747950-0d8f-4dca-abc1-91b77af6704e

import Definitions.hex_66.hex_80.Def_NCInterfaces
import Theorems.hex_c4.hex_15.Thm_Noncomputability_Advances_certificates_from_constructions
import Theorems.hex_57.hex_89.Thm_Noncomputability_hard_tests
import Theorems.hex_1c.hex_0c.Thm_Noncomputability_entropy_construction



open Noncomputability Noncomputability.Advances

theorem solution (ε : ℝ) : EstimatesBase ε ↔ 1 / 2 ≤ ε :=
  (Noncomputability.Advances.certificates_from_constructions hard_tests entropy_construction).2.2 ε
