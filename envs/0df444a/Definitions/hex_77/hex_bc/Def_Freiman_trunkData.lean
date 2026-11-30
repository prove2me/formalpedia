-- Prove2me | Definitions.hex_77.hex_bc.Def_Freiman_trunkData
-- name    : Freiman_trunkData
-- status  : Definition
-- author  : @tp
-- created : 2026-09-09T14:23:33.799742+00:00
-- url     : https://prove2.me/theorems/77bc190b-494e-4040-ace9-7914167de86c
-- title:
--   trunkData
-- statement:
--   Original pp120–126 trunk finite catalog and pure exact-rational endpoint/checker semantics. Report Proposition4.1 s15:trunk, printed report p28; original source pp120–126. Complete sixteen-state trunk certificate,58230 records,90 case plans, with three explicitly unfilled interfaces.
-- source:
--   Report Proposition4.1 s15:trunk, printed report p28; original source pp120–126. Complete sixteen-state trunk certificate,58230 records,90 case plans, with three explicitly unfilled interfaces.

import Definitions.hex_53.hex_20.Def_Freiman_trunkBoundData
import Definitions.hex_77.hex_ef.Def_Freiman_trunkWitnessData01
import Definitions.hex_c7.hex_ee.Def_Freiman_trunkWitnessData02
import Definitions.hex_50.hex_19.Def_Freiman_trunkWitnessData03
import Definitions.hex_14.hex_38.Def_Freiman_trunkWitnessData04
import Definitions.hex_fd.hex_05.Def_Freiman_trunkWitnessData05
import Definitions.hex_30.hex_ce.Def_Freiman_trunkWitnessData06
import Definitions.hex_46.hex_38.Def_Freiman_trunkWitnessData07
import Definitions.hex_85.hex_77.Def_Freiman_trunkWitnessData08
import Definitions.hex_b9.hex_e9.Def_Freiman_trunkWitnessData09
import Definitions.hex_dd.hex_91.Def_Freiman_trunkWitnessData10
import Definitions.hex_d5.hex_de.Def_Freiman_trunkWitnessData11
import Definitions.hex_0b.hex_45.Def_Freiman_trunkWitnessData12
import Definitions.hex_c8.hex_24.Def_Freiman_trunkWitnessData13
import Definitions.hex_37.hex_7f.Def_Freiman_trunkWitnessData14
import Definitions.hex_d5.hex_75.Def_Freiman_trunkWitnessData15
import Definitions.hex_14.hex_c9.Def_Freiman_trunkWitnessData16
import Definitions.hex_23.hex_dd.Def_Freiman_trunkWitnessData17
import Definitions.hex_11.hex_b9.Def_Freiman_trunkWitnessData18
import Definitions.hex_8e.hex_ef.Def_Freiman_trunkWitnessData19
import Definitions.hex_e0.hex_45.Def_Freiman_trunkWitnessData20
import Definitions.hex_30.hex_94.Def_Freiman_trunkWitnessData21
import Definitions.hex_1f.hex_33.Def_Freiman_trunkWitnessData22
import Definitions.hex_01.hex_c2.Def_Freiman_trunkWitnessData23
import Definitions.hex_22.hex_3a.Def_Freiman_trunkWitnessData24
import Definitions.hex_ac.hex_4e.Def_Freiman_trunkWitnessData25
import Definitions.hex_dd.hex_0c.Def_Freiman_trunkWitnessData26
import Definitions.hex_dd.hex_cf.Def_Freiman_trunkWitnessData27
import Definitions.hex_97.hex_ab.Def_Freiman_trunkWitnessData28
import Definitions.hex_bd.hex_df.Def_Freiman_trunkWitnessData29
import Definitions.hex_84.hex_52.Def_Freiman_trunkWitnessData30
import Definitions.hex_ea.hex_ed.Def_Freiman_trunkWitnessData31
import Definitions.hex_81.hex_3e.Def_Freiman_trunkWitnessData32
import Definitions.hex_d8.hex_db.Def_Freiman_trunkWitnessData33
import Definitions.hex_df.hex_1e.Def_Freiman_trunkWitnessData34
import Definitions.hex_f7.hex_ce.Def_Freiman_trunkWitnessData35
import Definitions.hex_23.hex_1f.Def_Freiman_trunkStateData00
import Definitions.hex_5d.hex_6d.Def_Freiman_trunkStateData01
import Definitions.hex_ed.hex_4b.Def_Freiman_trunkStateData02
import Definitions.hex_17.hex_a8.Def_Freiman_trunkStateData03
import Definitions.hex_67.hex_a3.Def_Freiman_trunkStateData04
import Definitions.hex_71.hex_1e.Def_Freiman_trunkStateData05
import Definitions.hex_4e.hex_af.Def_Freiman_trunkStateData06
import Definitions.hex_46.hex_90.Def_Freiman_trunkStateData07
import Definitions.hex_18.hex_ea.Def_Freiman_trunkStateData08
import Definitions.hex_5b.hex_d0.Def_Freiman_trunkStateData09
import Definitions.hex_ec.hex_5f.Def_Freiman_trunkStateData10
import Definitions.hex_b0.hex_58.Def_Freiman_trunkStateData11
import Definitions.hex_ac.hex_b1.Def_Freiman_trunkStateData12
import Definitions.hex_32.hex_7a.Def_Freiman_trunkStateData13
import Definitions.hex_85.hex_fc.Def_Freiman_trunkStateData14
import Definitions.hex_63.hex_23.Def_Freiman_trunkStateData15

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Freiman
def trunkDataWitnesses : Array TrunkWitness := trunkWitnessData01 ++ trunkWitnessData02 ++ trunkWitnessData03 ++ trunkWitnessData04 ++ trunkWitnessData05 ++ trunkWitnessData06 ++ trunkWitnessData07 ++ trunkWitnessData08 ++ trunkWitnessData09 ++ trunkWitnessData10 ++ trunkWitnessData11 ++ trunkWitnessData12 ++ trunkWitnessData13 ++ trunkWitnessData14 ++ trunkWitnessData15 ++ trunkWitnessData16 ++ trunkWitnessData17 ++ trunkWitnessData18 ++ trunkWitnessData19 ++ trunkWitnessData20 ++ trunkWitnessData21 ++ trunkWitnessData22 ++ trunkWitnessData23 ++ trunkWitnessData24 ++ trunkWitnessData25 ++ trunkWitnessData26 ++ trunkWitnessData27 ++ trunkWitnessData28 ++ trunkWitnessData29 ++ trunkWitnessData30 ++ trunkWitnessData31 ++ trunkWitnessData32 ++ trunkWitnessData33 ++ trunkWitnessData34 ++ trunkWitnessData35

def trunkCatalog : TrunkCatalog :=
  ⟨trunkDataBounds,trunkDataWitnesses,![trunkStateData00,trunkStateData01,trunkStateData02,trunkStateData03,trunkStateData04,trunkStateData05,trunkStateData06,trunkStateData07,trunkStateData08,trunkStateData09,trunkStateData10,trunkStateData11,trunkStateData12,trunkStateData13,trunkStateData14,trunkStateData15]⟩
end Freiman


