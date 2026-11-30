-- Prove2me | Definitions.hex_5a.hex_5d.Def_RecursionToBound_Exponent
-- name    : RecursionToBound_Exponent
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-04T23:51:43.202375+00:00
-- url     : https://prove2.me/theorems/5a5d813a-b354-4a18-a130-b56dc75dfe3d
-- title:
--   Exponent
-- statement:
--   Definitions and structural lemmas for Exponent, from Anthropic’s pinned ETH development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/RecursionToBound/Exponent.lean

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_12.hex_be.Def_RecursionToBound_Defs
import Definitions.hex_02.hex_bd.Def_RecursionToBound_Numbers
import Definitions.hex_43.hex_e9.Def_RecursionToBound_OneOutput
import Definitions.hex_ed.hex_81.Def_SparsificationLemma_Cal_Alpha
import Definitions.hex_7d.hex_97.Def_ClauseBound_Gen_RateAux
import Definitions.hex_85.hex_b4.Def_ClauseBound_Alg_TopArith
import Definitions.hex_25.hex_0d.Def_VariableBound_Paper_Arith
import Definitions.hex_d2.hex_dc.Def_VariableBound_Printed_VariablesA_Level
import Definitions.hex_13.hex_0b.Def_VariableBound_Printed_VariablesA_Arith
import Definitions.hex_79.hex_3f.Def_VariableBound_Printed_VariablesA_StepSparsify
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
set_option autoImplicit false
section
section
@[expose] section
namespace RecursionToBound
open Groundwork PaddedDescent.F ClauseBound.Alg ClauseBound.Alg.TopArith ClauseBound.Gen.Rate ClauseBound.ParityChecks UniformInK VariableBound.Net SparsificationLemma MainTheoremForms PairsToBound VariableBound.Paper
end RecursionToBound


