-- Prove2me | solution 1 for FiniteTempPolyakovCerts.all_25_finite_temp_benchmarks_certified
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:03:57.941135+00:00
-- url     : https://prove2.me/submissions/daa5bd0b-93da-4b4c-af05-12b69dad0e74

import Definitions.hex_de.hex_94.Def_FiniteTempPolyakovCerts_8BEV94
import Theorems.hex_1a.hex_64.Thm_FiniteTempPolyakovCerts_finite_temp_combinatorics_verified
import Theorems.hex_d6.hex_df.Thm_FiniteTempPolyakovCerts_table1_confinement_mass_certified
import Theorems.hex_78.hex_50.Thm_FiniteTempPolyakovCerts_table2_dobrushin_thresholds_certified
import Theorems.hex_ce.hex_3a.Thm_FiniteTempPolyakovCerts_table3_anisotropic_be_certified

open FiniteTempPolyakovCerts

theorem solution :
    check_finite_temp_combinatorics = true /\
    check_table1_confinement = true /\
    check_table2_thresholds = true /\
    check_table3_anisotropic_be = true := by
  exact And.intro finite_temp_combinatorics_verified
    (And.intro table1_confinement_mass_certified
      (And.intro table2_dobrushin_thresholds_certified table3_anisotropic_be_certified))
