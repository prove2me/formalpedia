-- Prove2me | Definitions.hex_6f.hex_e9.Def_ULHC
-- name    : ULHC
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-24T05:46:28.991801+00:00
-- url     : https://prove2.me/theorems/6fe9c518-9c2a-4306-8281-550a39962d3e
-- title:
--   ULHC
-- statement:
--   Definitions and structural lemmas for ULHC, from zzyzek/SolidGridGraphHamiltonianCycle2D-Lean contributors (see pinned CC0-1.0 LICENSE and source headers)'s pinned Umans-Lenhart Hamiltonian-cycle algorithm for solid grid graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/zzyzek/SolidGridGraphHamiltonianCycle2D-Lean/blob/ff168b1a209d760cb25b5b85c7f7059ee34bff97/ULHC.lean

import Definitions.hex_d0.hex_0c.Def_ULHC_Grid
import Definitions.hex_b5.hex_8a.Def_ULHC_Potential
import Definitions.hex_df.hex_9a.Def_ULHC_Arcs
import Definitions.hex_6d.hex_d4.Def_ULHC_D
import Definitions.hex_35.hex_10.Def_ULHC_Conn
import Definitions.hex_63.hex_c5.Def_ULHC_Planar
import Definitions.hex_04.hex_c2.Def_ULHC_Graph
import Definitions.hex_78.hex_72.Def_ULHC_Flip
import Definitions.hex_13.hex_13.Def_ULHC_AFlip
import Definitions.hex_75.hex_97.Def_ULHC_Iso
import Definitions.hex_a8.hex_a6.Def_ULHC_Strip
import Definitions.hex_c2.hex_73.Def_ULHC_StripCount
import Definitions.hex_6d.hex_ca.Def_ULHC_Walk
import Definitions.hex_26.hex_91.Def_ULHC_Phase
import Definitions.hex_ef.hex_96.Def_ULHC_Phase2
import Definitions.hex_d9.hex_7a.Def_ULHC_TheoremA
import Definitions.hex_5e.hex_0f.Def_ULHC_V2
import Definitions.hex_da.hex_e4.Def_ULHC_Chain
import Definitions.hex_df.hex_ae.Def_ULHC_L57
import Definitions.hex_50.hex_78.Def_ULHC_Dual
import Definitions.hex_58.hex_f6.Def_ULHC_V2Seq
import Definitions.hex_5f.hex_11.Def_ULHC_TwoFactor
import Definitions.hex_96.hex_fd.Def_ULHC_Comp
import Definitions.hex_8d.hex_77.Def_ULHC_Reroute
import Definitions.hex_05.hex_73.Def_ULHC_Counts
import Definitions.hex_6a.hex_93.Def_ULHC_Created
import Definitions.hex_5e.hex_e6.Def_ULHC_Cr2
import Definitions.hex_0d.hex_75.Def_ULHC_CrPath
import Definitions.hex_b7.hex_d1.Def_ULHC_Enum
import Definitions.hex_52.hex_c9.Def_ULHC_MinPath
import Definitions.hex_ff.hex_4b.Def_ULHC_Near
import Definitions.hex_b2.hex_ee.Def_ULHC_Touch
import Definitions.hex_60.hex_f3.Def_ULHC_Stacked
import Definitions.hex_f2.hex_47.Def_ULHC_NearGeo
import Definitions.hex_9a.hex_46.Def_ULHC_NearChain
import Definitions.hex_df.hex_6b.Def_ULHC_NearLemma
import Definitions.hex_0d.hex_ee.Def_ULHC_Reverse
import Definitions.hex_f7.hex_95.Def_ULHC_LinkGraph
import Definitions.hex_4d.hex_33.Def_ULHC_Algorithm
import Definitions.hex_3d.hex_0f.Def_ULHC_AlgComplete
import Definitions.hex_99.hex_12.Def_ULHC_ChainLinks
import Definitions.hex_ee.hex_47.Def_ULHC_NearCA
import Definitions.hex_23.hex_d9.Def_ULHC_PathComplete
import Definitions.hex_95.hex_40.Def_ULHC_CostAlg
import Definitions.hex_b0.hex_83.Def_ULHC_Main
import Definitions.hex_fe.hex_26.Def_ULHC_Timed_Alg
set_option autoImplicit true


