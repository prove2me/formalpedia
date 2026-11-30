-- Prove2me | Definitions.hex_52.hex_1f.Def_StepSparsify_CalLeaves
-- name    : StepSparsify_CalLeaves
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-04T23:25:38.847248+00:00
-- url     : https://prove2.me/theorems/521fd32a-e0c1-45e8-a8e3-045f5f3e9754
-- title:
--   Cal Leaves
-- statement:
--   Definitions and structural lemmas for Cal Leaves, from Anthropic’s pinned ETH development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/sparsification/StepSparsify/CalLeaves.lean

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_15.hex_ac.Def_StepSparsify_Defs
import Definitions.hex_a5.hex_4c.Def_StepSparsify_CalNumbers
import Definitions.hex_ed.hex_81.Def_SparsificationLemma_Cal_Alpha
import Definitions.hex_95.hex_50.Def_SparsificationLemma_Cal_Real
import Definitions.hex_37.hex_82.Def_SparsificationLemma_Cal_Facts
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
set_option autoImplicit false
section
section
@[expose] section
namespace StepSparsify
open Finset Groundwork Groundwork.Sparsify CountKSat SparsificationLemma
end StepSparsify


