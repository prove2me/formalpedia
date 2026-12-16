-- Prove2me | solution 1 for Leopoldt.leopoldt_totallyReal_galois
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-09-09T23:56:37.451033+00:00
-- url     : https://prove2.me/submissions/df43116e-1a81-45d8-adc8-d9a809263b06

import Theorems.hex_72.hex_de.Thm_Leopoldt_galois_totallyReal_injection
import Theorems.hex_df.hex_e9.Thm_Leopoldt_leopoldtConjecture_iff_exists_continuous_injection
import Definitions.hex_ac.hex_4a.Def_LeopoldtDefect

open NumberField

theorem solution (p : ℕ) [Fact p.Prime] (hp : Odd p)
    (L : Type*) [Field L] [NumberField L] [IsTotallyReal L] [IsGalois ℚ L] :
    Leopoldt.LeopoldtConjecture p L :=
  (Leopoldt.leopoldtConjecture_iff_exists_continuous_injection p L).mpr
    (Leopoldt.galois_totallyReal_injection p hp L)
