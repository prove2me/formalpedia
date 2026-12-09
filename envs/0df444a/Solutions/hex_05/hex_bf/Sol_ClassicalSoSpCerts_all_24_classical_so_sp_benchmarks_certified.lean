-- Prove2me | solution 1 for ClassicalSoSpCerts.all_24_classical_so_sp_benchmarks_certified
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:33:52.590646+00:00
-- url     : https://prove2.me/submissions/4cc67f1b-ac71-46cc-b476-2ca00de73b25

import Definitions.hex_e0.hex_cf.Def_ClassicalSoSpCerts_8ZZ9SM
import Theorems.hex_37.hex_34.Thm_ClassicalSoSpCerts_classical_kraft_and_combinatorics_verified
import Theorems.hex_87.hex_20.Thm_ClassicalSoSpCerts_table1_center_dichotomy_certified
import Theorems.hex_aa.hex_d5.Thm_ClassicalSoSpCerts_table2_andreief_free_energy_certified
import Theorems.hex_2d.hex_c2.Thm_ClassicalSoSpCerts_table3_bakry_emery_duality_certified

open ClassicalSoSpCerts

theorem solution :
    checkThresholds = true ∧ checkT1 = true ∧ checkT2 = true ∧ checkT3 = true :=
  ⟨classical_kraft_and_combinatorics_verified,
   table1_center_dichotomy_certified,
   table2_andreief_free_energy_certified,
   table3_bakry_emery_duality_certified⟩
