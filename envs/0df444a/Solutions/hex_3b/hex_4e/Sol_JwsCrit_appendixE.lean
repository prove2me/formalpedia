-- Prove2me | solution 1 for JwsCrit.appendixE
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-18T23:42:10.164807+00:00
-- url     : https://prove2.me/submissions/215b85c3-f900-4530-986b-4475c95f0dd3

import Mathlib
import Definitions.hex_a8.hex_ec.Def_JwsCrit

namespace JwsCrit

theorem aux_main_appendixE :
    wellFormed ⟨["alg", "crit", "http://example.invalid/UNDEFINED"],
      ["http://example.invalid/UNDEFINED"]⟩ ∧
    ¬ processable [] ⟨["alg", "crit", "http://example.invalid/UNDEFINED"],
      ["http://example.invalid/UNDEFINED"]⟩ ∧
    processable ["http://example.invalid/UNDEFINED"]
      ⟨["alg", "crit", "http://example.invalid/UNDEFINED"],
        ["http://example.invalid/UNDEFINED"]⟩ := by
  refine ⟨by decide, by decide, by decide⟩

end JwsCrit

open JwsCrit

theorem solution :
    wellFormed ⟨["alg", "crit", "http://example.invalid/UNDEFINED"],
      ["http://example.invalid/UNDEFINED"]⟩ ∧
    ¬ processable [] ⟨["alg", "crit", "http://example.invalid/UNDEFINED"],
      ["http://example.invalid/UNDEFINED"]⟩ ∧
    processable ["http://example.invalid/UNDEFINED"]
      ⟨["alg", "crit", "http://example.invalid/UNDEFINED"],
        ["http://example.invalid/UNDEFINED"]⟩ :=
  JwsCrit.aux_main_appendixE
