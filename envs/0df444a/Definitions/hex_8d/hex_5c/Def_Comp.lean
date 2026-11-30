-- Prove2me | Definitions.hex_8d.hex_5c.Def_Comp
-- name    : Comp
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-23T01:41:37.622613+00:00
-- url     : https://prove2.me/theorems/8d5c200f-1071-474e-abfd-fc554c84de69
-- title:
--   Comp
-- statement:
--   Definitions and structural lemmas for Comp, from Gabriel Santos and contributors. Lean reformalization following Maximilian Schäffeler and Mohammad Abdulaziz’s Isabelle AFP proof strategy.'s pinned Correctness of policy iteration for discounted Markov decision processes development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/gabrielhrs/markovgames/blob/1814771f360f11f8486c30bee81106dcf0b1a524/Comp.lean

import Definitions.hex_33.hex_e1.Def_Comp_Lattice
import Definitions.hex_1e.hex_75.Def_Comp_Basic
import Definitions.hex_45.hex_bc.Def_Comp_MatrixGameQ
import Definitions.hex_72.hex_97.Def_Comp_Search
import Definitions.hex_1e.hex_aa.Def_Comp_Shapley
import Definitions.hex_7f.hex_c3.Def_Comp_Iterate
import Definitions.hex_1c.hex_8c.Def_Comp_Reach
import Definitions.hex_c4.hex_62.Def_Comp_Qualitative
import Definitions.hex_6b.hex_ef.Def_Comp_FixLoop
import Definitions.hex_0d.hex_99.Def_Comp_QualitativeFinset
import Definitions.hex_88.hex_41.Def_Comp_QualitativeLimitFinset
import Definitions.hex_b8.hex_95.Def_Comp_QualitativeAlmostFinset
import Definitions.hex_3a.hex_24.Def_Comp_QualitativeLimitReach
import Definitions.hex_2e.hex_09.Def_Comp_Objective
import Definitions.hex_60.hex_52.Def_Comp_ModelData
import Definitions.hex_d9.hex_25.Def_Comp_ModelDataQualitative
import Definitions.hex_f0.hex_8c.Def_Comp_RockPaperScissorsQ
import Definitions.hex_0a.hex_2d.Def_Comp_TwoStateQ
import Definitions.hex_3e.hex_5b.Def_Comp_SafetyChainQ
import Definitions.hex_6b.hex_4f.Def_Comp_HideOrRunQ
import Definitions.hex_08.hex_81.Def_Comp_LeakyGateQ
import Definitions.hex_3d.hex_f0.Def_Comp_HideOrRunDataQ
set_option autoImplicit true


