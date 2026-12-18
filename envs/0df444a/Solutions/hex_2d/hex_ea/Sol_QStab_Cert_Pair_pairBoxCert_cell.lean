-- Prove2me | solution 1 for QStab.Cert.Pair.pairBoxCert_cell
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-17T21:38:43.985488+00:00
-- url     : https://prove2.me/submissions/ccb432fe-9e76-49ef-9cfe-a1d19290966d

import Theorems.hex_78.hex_67.Thm_QStab_Cert_Pair_pairBoxCert_M0
import Theorems.hex_a3.hex_28.Thm_QStab_Cert_Pair_pairBoxCert_M1
import Theorems.hex_b8.hex_9e.Thm_QStab_Cert_Pair_pairBoxCert_M2
import Theorems.hex_03.hex_99.Thm_QStab_Cert_Pair_pairBoxCert_M3
import Theorems.hex_e7.hex_af.Thm_QStab_Cert_Pair_pairBoxCert_M4
import Theorems.hex_49.hex_9e.Thm_QStab_Cert_Pair_pairBoxCert_M5
import Theorems.hex_3f.hex_ea.Thm_QStab_Cert_Pair_pairBoxCert_M6
import Theorems.hex_27.hex_ae.Thm_QStab_Cert_Pair_pairBoxCert_M7
import Theorems.hex_9d.hex_e8.Thm_QStab_Cert_Pair_pairBoxCert_M8
import Theorems.hex_1c.hex_0e.Thm_QStab_Cert_Pair_pairBoxCert_M9
import Definitions.hex_46.hex_52.Def_QStab_Stage2_Defs
import Definitions.hex_0b.hex_9d.Def_QStab_Stage2_PairReduction
import Mathlib.Tactic.FinCases

set_option autoImplicit false

open QStab.Sec9

theorem solution (k : Fin 10) : PairBoxCert (cell k) := by
  fin_cases k
  · exact QStab.Cert.Pair.pairBoxCert_M0
  · exact QStab.Cert.Pair.pairBoxCert_M1
  · exact QStab.Cert.Pair.pairBoxCert_M2
  · exact QStab.Cert.Pair.pairBoxCert_M3
  · exact QStab.Cert.Pair.pairBoxCert_M4
  · exact QStab.Cert.Pair.pairBoxCert_M5
  · exact QStab.Cert.Pair.pairBoxCert_M6
  · exact QStab.Cert.Pair.pairBoxCert_M7
  · exact QStab.Cert.Pair.pairBoxCert_M8
  · exact QStab.Cert.Pair.pairBoxCert_M9
