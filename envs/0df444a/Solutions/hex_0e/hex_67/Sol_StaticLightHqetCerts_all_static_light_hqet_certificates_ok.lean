-- Prove2me | solution 1 for StaticLightHqetCerts.all_static_light_hqet_certificates_ok
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:07:19.120283+00:00
-- url     : https://prove2.me/submissions/99abc804-fd5d-4658-8cd6-691a42dda5bc

import Definitions.hex_68.hex_04.Def_StaticLightHqetCerts_9TJANK
import Theorems.hex_92.hex_08.Thm_StaticLightHqetCerts_be4d_heavy_light_ok
import Theorems.hex_00.hex_cd.Thm_StaticLightHqetCerts_heavy_light_floors_ok
import Theorems.hex_7c.hex_4d.Thm_StaticLightHqetCerts_hqet_structure_ok
import Theorems.hex_99.hex_07.Thm_StaticLightHqetCerts_murnaghan_nakayama_1d_ok

open StaticLightHqetCerts

theorem solution :
    checkHeavyLightFloors = true ∧ checkMurnaghanNakayama1D = true ∧
    checkBE4DHeavyLight = true ∧ checkHqetStructure = true :=
  ⟨heavy_light_floors_ok, murnaghan_nakayama_1d_ok, be4d_heavy_light_ok, hqet_structure_ok⟩
