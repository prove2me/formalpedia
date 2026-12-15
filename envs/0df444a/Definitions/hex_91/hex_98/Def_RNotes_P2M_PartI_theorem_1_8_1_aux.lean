-- Prove2me | Definitions.hex_91.hex_98.Def_RNotes_P2M_PartI_theorem_1_8_1_aux
-- name    : RNotes_P2M_PartI_theorem_1_8_1_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T02:56:54.757769+00:00
-- url     : https://prove2.me/theorems/919817a8-49a0-5829-b7e5-5eb479cf4177
-- title:
--   Lost Notebook formalization support module P2M.PartI.theorem_1_8_1_aux
-- statement:
--   Support module `RNotes.P2M.PartI.theorem_1_8_1_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 1 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.theorem_1_8_1_aux of the rnote repository at 4d5ddaa8.

import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_19.hex_3a.Def_RamanujanLostNotebook_PartI_shared_thetaChi
import Definitions.hex_14.hex_43.Def_RNotes_P2M_PartI_entry_1_8_1_p01
import Definitions.hex_dc.hex_64.Def_RNotes_P2M_PartI_entry_1_6_1_p03
import Definitions.hex_e7.hex_31.Def_RNotes_P2M_PartI_entry_1_6_1_p01
import Definitions.hex_d5.hex_3c.Def_RNotes_P2M_PartI_theorem_1_6_1_p01
import Definitions.hex_fe.hex_a2.Def_RNotes_P2M_PartI_entry_1_7_1_p01
import Definitions.hex_97.hex_90.Def_RNotes_P2M_PartI_entry_1_7_1_p02
import Definitions.hex_4b.hex_d0.Def_RNotes_P2M_PartI_entry_1_7_1_aux
import Definitions.hex_b3.hex_c2.Def_RNotes_P2M_PartI_entry_1_8_1_p02_aux
import Definitions.hex_c1.hex_88.Def_RNotes_P2M_PartI_entry_1_9_1_core_aux
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

namespace RamanujanLostNotebook.PartI

structure T181Setup (t : ℂ) where
  q : ℂ
  mu : ℂ
  A : ℂ
  B : ℂ
  C : ℂ
  C5 : ℂ
  E2 : ℂ
  E10 : ℂ
  hqdef : q = Complex.exp t
  hmu : mu = ch1R t * ch1R (4 * t)
  hA : A = thetaPhi q
  hB : B = thetaPhi (q ^ 5)
  hC : C = thetaChi q
  hC5 : C5 = thetaChi (q ^ 5)
  hE2 : E2 = entry163E (q ^ 2)
  hE10 : E10 = entry163E (q ^ 10)
  hq0 : q ≠ 0
  hqnorm : ‖q‖ < 1
  hA0 : A ≠ 0
  hB0 : B ≠ 0
  hE20 : E2 ≠ 0
  hE100 : E10 ≠ 0
  hC0 : C ≠ 0
  hC50 : C5 ≠ 0
  hchi2 : C ^ 2 = A / E2
  hchi5 : C5 ^ 2 = B / E10
  hphi : A ^ 2 - 5 * B ^ 2 = -4 * E2 ^ 2 * C5 / C
  hdiff : A ^ 2 - B ^ 2 = 4 * q * ramanujanTheta q (q ^ 9) * ramanujanTheta (q ^ 3) (q ^ 7)
  hdiff_ne : A ^ 2 - B ^ 2 ≠ 0
  hsum : A + B ≠ 0
  hAB : A - B ≠ 0
  hmod3 : E2 ^ 3 / (q * E10 ^ 3) = A / B * (5 * B ^ 2 - A ^ 2) / (A ^ 2 - B ^ 2)
  hI : (5 * B ^ 2 - A ^ 2) ^ 2 = 16 * B * E2 ^ 5 / (A * E10)
  h5B : 5 * B ^ 2 - A ^ 2 ≠ 0
  hqrel : q * E10 ^ 3 * A * (5 * B ^ 2 - A ^ 2) = E2 ^ 3 * B * (A ^ 2 - B ^ 2)
  hH : 16 * q * E2 ^ 2 * E10 ^ 2 = (A ^ 2 - B ^ 2) * (5 * B ^ 2 - A ^ 2)
  hL : A / B = (1 + mu) / (1 - mu)

end RamanujanLostNotebook.PartI


