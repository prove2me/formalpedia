-- Prove2me | solution 1 for NaikHisqQcdCerts.all_naik_hisq_qcd_certificates_ok
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:32:40.19463+00:00
-- url     : https://prove2.me/submissions/0c43d912-5b84-4cec-9410-e4a4eed2dd51

import Definitions.hex_c7.hex_74.Def_NaikHisqQcdCerts_85PSQ3
import Theorems.hex_c6.hex_46.Thm_NaikHisqQcdCerts_all_field_ct_ok
import Theorems.hex_57.hex_3a.Thm_NaikHisqQcdCerts_be4d_naik_ok
import Theorems.hex_17.hex_b4.Thm_NaikHisqQcdCerts_exact_1d_three_pole_ok
import Theorems.hex_9c.hex_63.Thm_NaikHisqQcdCerts_naik_combinatorics_ok

open NaikHisqQcdCerts

theorem solution :
    checkAllFieldCT = true ∧ checkExact1DThreePole = true ∧
    checkBE4DNaik = true ∧ checkNaikCombinatorics = true :=
  ⟨all_field_ct_ok, exact_1d_three_pole_ok, be4d_naik_ok, naik_combinatorics_ok⟩
