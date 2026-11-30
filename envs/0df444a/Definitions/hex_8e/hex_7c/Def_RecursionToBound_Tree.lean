-- Prove2me | Definitions.hex_8e.hex_7c.Def_RecursionToBound_Tree
-- name    : RecursionToBound_Tree
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-04T23:46:38.746853+00:00
-- url     : https://prove2.me/theorems/8e7c6c26-6ce7-4cc0-b7b1-cbeb9e7fb4cf
-- title:
--   Tree
-- statement:
--   Definitions and structural lemmas for Tree, from Anthropic’s pinned ETH development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/RecursionToBound/Tree.lean

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_12.hex_be.Def_RecursionToBound_Defs
import Definitions.hex_61.hex_fa.Def_SparsificationLemma_StepSparsify
import Definitions.hex_54.hex_69.Def_SparsificationLemma_Side
import Definitions.hex_3b.hex_ad.Def_SparsificationLemma_One
import Definitions.hex_37.hex_82.Def_SparsificationLemma_Cal_Facts
import Definitions.hex_52.hex_1f.Def_StepSparsify_CalLeaves
import Definitions.hex_d2.hex_dc.Def_VariableBound_Printed_VariablesA_Level
import Definitions.hex_67.hex_6c.Def_VariableBound_Printed_VariablesA_Main
import Definitions.hex_1d.hex_2f.Def_ClauseBound_Alg_Decode
import Mathlib.Analysis.SpecialFunctions.Pow.Real
set_option autoImplicit false
section
section
@[expose] section
namespace RecursionToBound
open Finset Turing Groundwork Groundwork.Prog PaddedDescent PaddedDescent.F CountKSat CountKSatRate ClauseBound.Alg ClauseBound.TopN ClauseBound.ParityChecks UniformInK VariableBound VariableBound.Net SparsificationLemma MainTheoremForms PairsToBound
open PaddedDescent.F.Mark (occ)
open Sat3 (CNF)
namespace Eps
end Eps
end RecursionToBound


