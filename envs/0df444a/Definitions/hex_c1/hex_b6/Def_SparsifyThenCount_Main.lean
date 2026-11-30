-- Prove2me | Definitions.hex_c1.hex_b6.Def_SparsifyThenCount_Main
-- name    : SparsifyThenCount_Main
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-05T08:18:58.102227+00:00
-- url     : https://prove2.me/theorems/c1b6cba0-140a-4216-9434-bda7f90ddf27
-- title:
--   Main
-- statement:
--   Definitions and structural lemmas for Main, from Anthropic’s pinned ETH development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/SparsifyThenCount/Main.lean

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_3a.hex_58.Def_UniformInKStatement
import Definitions.hex_6e.hex_31.Def_SparsifyThenCount_Defs
import Definitions.hex_c4.hex_e6.Def_UniformInK_Top_Defs
import Definitions.hex_22.hex_01.Def_VariableBound_Printed_ThmVariablesADefs
import Definitions.hex_4b.hex_22.Def_SparsifyThenCount_Correct
import Definitions.hex_df.hex_7a.Def_SparsifyThenCount_CorrectB
import Definitions.hex_ed.hex_34.Def_SparsifyThenCount_CertTop
import Definitions.hex_59.hex_29.Def_SparsifyThenCount_CertBoth
import Definitions.hex_49.hex_64.Def_SparsifyThenCount_Tied
import Definitions.hex_60.hex_fc.Def_VariableBound_MainPrinted
import Definitions.hex_66.hex_13.Def_VariableBound_Printed_Tied
import Definitions.hex_6b.hex_87.Def_VariableBound_Printed_TiedDefs
import Definitions.hex_7c.hex_0d.Def_ClauseBound_Gen_Defs
import Definitions.hex_e3.hex_d1.Def_VariableBound_Paper_Decide
import Definitions.hex_67.hex_6c.Def_VariableBound_Printed_VariablesA_Main
import Definitions.hex_d2.hex_dc.Def_VariableBound_Printed_VariablesA_Level
import Definitions.hex_75.hex_35.Def_VariableBound_Top_Time
import Definitions.hex_1d.hex_3e.Def_VariableBound_Top_Budget
import Definitions.hex_a9.hex_db.Def_VariableBound_Top_CorrectB
import Definitions.hex_4a.hex_54.Def_VariableBound_Top_Arith
import Definitions.hex_22.hex_5d.Def_VariableBound_Top_ArithPlan
import Definitions.hex_ec.hex_26.Def_StepSparsify_WalkCount
import Definitions.hex_aa.hex_8e.Def_StepSparsify_CertWalk
import Definitions.hex_cc.hex_0c.Def_StepSparsify_CalServes
import Definitions.hex_15.hex_ac.Def_StepSparsify_Defs
import Definitions.hex_6e.hex_96.Def_UniformInK_Top_Correct
import Definitions.hex_86.hex_05.Def_UniformInK_Top_CorrectB
import Definitions.hex_c1.hex_0f.Def_UniformInK_Top_Leaves
import Definitions.hex_d2.hex_cd.Def_ClauseBound_MainBoth
import Definitions.hex_da.hex_63.Def_ClauseBound_Both_TimeM
import Definitions.hex_85.hex_b4.Def_ClauseBound_Alg_TopArith
import Definitions.hex_8c.hex_53.Def_ClauseBound_Alg_TopVal
import Definitions.hex_1d.hex_2f.Def_ClauseBound_Alg_Decode
import Definitions.hex_6b.hex_10.Def_CountKSatRate_Pad
import Definitions.hex_7e.hex_c0.Def_CountKSatRate_Brute
set_option autoImplicit false
section
section
@[expose] section
namespace SparsifyThenCount
open Groundwork PaddedDescent PaddedDescent.F CountKSat CountKSatRate ClauseBound.Alg ClauseBound.Both ClauseBound.ParityChecks ClauseBound.TopN UniformInK VariableBound VariableBound.Decide
end SparsifyThenCount
namespace SatM
end SatM
namespace MainTheoremForms
open CountKSatRate ClauseBound.Alg
end MainTheoremForms


