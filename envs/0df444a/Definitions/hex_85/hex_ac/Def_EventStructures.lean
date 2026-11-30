-- Prove2me | Definitions.hex_85.hex_ac.Def_EventStructures
-- name    : EventStructures
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-22T21:24:49.506017+00:00
-- url     : https://prove2.me/theorems/85ac9049-71b9-4024-8e46-d94e2e28835a
-- title:
--   Event Structures
-- statement:
--   Definitions and structural lemmas for Event Structures, from Vikraman Choudhury's pinned Correct rollback in finite event structures development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/vikraman/event-structures/blob/cbc44b31dd3613d03da2735597d48fb9d4872fdf/EventStructures.lean

import Definitions.hex_1a.hex_c7.Def_EventStructures_Family_Basic
import Definitions.hex_00.hex_ec.Def_EventStructures_Prime_Basic
import Definitions.hex_79.hex_81.Def_EventStructures_Prime_Configuration
import Definitions.hex_3c.hex_5f.Def_EventStructures_Family_Trace
import Definitions.hex_a9.hex_a8.Def_EventStructures_Family_Path
import Definitions.hex_5c.hex_11.Def_EventStructures_Family_Computation
import Definitions.hex_e1.hex_0b.Def_EventStructures_Family_Reachability
import Definitions.hex_de.hex_17.Def_EventStructures_Family_LTSI
import Definitions.hex_ab.hex_7a.Def_EventStructures_Family_Rollback
import Definitions.hex_82.hex_69.Def_EventStructures_Prime_Rollback
import Definitions.hex_69.hex_c9.Def_EventStructures_General_Basic
import Definitions.hex_ff.hex_ac.Def_EventStructures_General_Stable
import Definitions.hex_df.hex_b6.Def_EventStructures_Stable_Basic
import Definitions.hex_c2.hex_fa.Def_EventStructures_Stable_Prime
import Definitions.hex_93.hex_3b.Def_EventStructures_Stable_Rollback
import Definitions.hex_0b.hex_f9.Def_EventStructures_Stable_LTSI
import Definitions.hex_08.hex_a8.Def_EventStructures_Stable_Replay
import Definitions.hex_34.hex_8c.Def_EventStructures_Family_Log
import Definitions.hex_8d.hex_99.Def_EventStructures_Prime_Log
import Definitions.hex_18.hex_68.Def_EventStructures_Family_Replay
import Definitions.hex_a6.hex_a4.Def_EventStructures_Prime_Replay
import Definitions.hex_97.hex_67.Def_EventStructures_LTS_Basic
import Definitions.hex_6c.hex_be.Def_EventStructures_Prime_LTSI
import Definitions.hex_d5.hex_e0.Def_EventStructures_CCS_Syntax
import Definitions.hex_2b.hex_7d.Def_EventStructures_CCS_Par
import Definitions.hex_b1.hex_cd.Def_EventStructures_CCS_Semantics
import Definitions.hex_c1.hex_8d.Def_EventStructures_CCS_Bisimulation
set_option autoImplicit true


