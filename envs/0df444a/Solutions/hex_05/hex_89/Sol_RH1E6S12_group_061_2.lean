-- Prove2me | solution 2 for RH1E6S12.group_061
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T04:37:06.262545+00:00
-- url     : https://prove2.me/submissions/31b899ea-b6be-465c-b6e9-89c28d6e0443

import Definitions.hex_3e.hex_79.Def_ArdaRH65K_DlvpTheta
import Definitions.hex_6e.hex_a7.Def_ArdaRH65K_Probes_ArbEconomics_Sound
import Definitions.hex_6f.hex_34.Def_ArdaRH65K_RS4_Sound
import Definitions.hex_85.hex_b3.Def_ArdaRH65K_RS5_Band
import Definitions.hex_d6.hex_40.Def_ArdaRH65K_RS5_Sound
import Definitions.hex_84.hex_73.Def_ArdaRH65K_RS5_Z
import Definitions.hex_c4.hex_e4.Def_ArdaRH65K_RSTheta
import Definitions.hex_7b.hex_b2.Def_ArdaRH65K_RS_B2
import Definitions.hex_94.hex_66.Def_ArdaRH65K_RS_B3
import Definitions.hex_36.hex_65.Def_ArdaRH65K_RS_B3Sharp
import Definitions.hex_be.hex_37.Def_ArdaRH65K_RS_C0
import Definitions.hex_6f.hex_a3.Def_ArdaRH65K_RS_Entire
import Definitions.hex_a3.hex_b6.Def_ArdaRH65K_RS_Fold
import Definitions.hex_ef.hex_bd.Def_ArdaRH65K_RS_Kernel
import Definitions.hex_17.hex_42.Def_ArdaRH65K_RS_Mellin
import Definitions.hex_e7.hex_0f.Def_ArdaRH65K_RS_Strip
import Definitions.hex_27.hex_51.Def_ArdaRH65K_ThetaConverge
import Definitions.hex_1e.hex_d9.Def_ArdaRH65K_ThetaValue
import Definitions.hex_1d.hex_6f.Def_ArdaRH65K_XiLineZeros
import Definitions.hex_fc.hex_6c.Def_ArdaRS_Arithmetic
import Definitions.hex_f3.hex_3d.Def_ArdaRS_Band
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Definitions.hex_a0.hex_9c.Def_ArdaRS_Dyadic
import Definitions.hex_f5.hex_55.Def_ArdaRS_DyadicOps
import Definitions.hex_de.hex_af.Def_ArdaRS_Evaluator
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_4d.hex_6e.Thm_RH1E6S12_part_061_0
import Theorems.hex_d0.hex_13.Thm_RH1E6S12_part_061_1
import Theorems.hex_6a.hex_61.Thm_RH1E6S12_part_061_2
import Theorems.hex_05.hex_b4.Thm_RH1E6S12_part_061_3

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem solution : RS5.BandZeros ((48066819428 : ℝ) / 65536) ((48102692684 : ℝ) / 65536) 1016 := by
  simpa using (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S12.part_061_0 RH1E6S12.part_061_1) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S12.part_061_2 RH1E6S12.part_061_3))
