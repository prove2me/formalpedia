-- Prove2me | solution 1 for HeatKernelMantonCerts.all_24_hk_manton_benchmarks_certified
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:10:03.118294+00:00
-- url     : https://prove2.me/submissions/904d7c0b-e989-4d3f-a261-97dd622c5c06

import Definitions.hex_0b.hex_3f.Def_HeatKernelMantonCerts_8RSSHN
import Theorems.hex_50.hex_e9.Thm_HeatKernelMantonCerts_hk_manton_combinatorics_verified
import Theorems.hex_97.hex_f1.Thm_HeatKernelMantonCerts_table1_2d_actions_certified
import Theorems.hex_53.hex_3e.Thm_HeatKernelMantonCerts_table2_semigroup_enclosures_certified
import Theorems.hex_3b.hex_dc.Thm_HeatKernelMantonCerts_table3_confinement_and_bakry_certified

open HeatKernelMantonCerts

theorem solution :
    combinatoricsCheck = true ∧ table1Check = true ∧ table2Check = true ∧ table3Check = true :=
  ⟨hk_manton_combinatorics_verified, table1_2d_actions_certified, table2_semigroup_enclosures_certified, table3_confinement_and_bakry_certified⟩
