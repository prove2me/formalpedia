-- Prove2me | Definitions.hex_61.hex_fa.Def_SparsificationLemma_StepSparsify
-- name    : SparsificationLemma_StepSparsify
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-04T23:20:34.601562+00:00
-- url     : https://prove2.me/theorems/61fa8143-f759-40cc-af0f-82fc3ce1a627
-- title:
--   Step Sparsify
-- statement:
--   Definitions and structural lemmas for Step Sparsify, from Anthropic’s pinned ETH development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/sparsification/SparsificationLemma/StepSparsify.lean

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_7a.hex_6a.Def_SparsificationLemma_StepSparsifyDefs
import Definitions.hex_95.hex_51.Def_SparsificationLemma_Nodes
import Definitions.hex_3b.hex_ad.Def_SparsificationLemma_One
import Definitions.hex_54.hex_69.Def_SparsificationLemma_Side
import Definitions.hex_64.hex_d6.Def_SparsificationLemma_Len
import Definitions.hex_ae.hex_d2.Def_SparsificationLemma_Cal_Main
import Definitions.hex_ed.hex_81.Def_SparsificationLemma_Cal_Alpha
import Definitions.hex_95.hex_50.Def_SparsificationLemma_Cal_Real
import Definitions.hex_a0.hex_d7.Def_SparsificationLemma_Cal_Beta
import Definitions.hex_37.hex_82.Def_SparsificationLemma_Cal_Facts
import Definitions.hex_31.hex_e1.Def_SparsificationLemma_Cal_Thr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
set_option autoImplicit false
section
section
@[expose] section
namespace SparsificationLemma.StepSparsify
open Finset Groundwork Groundwork.Prog Groundwork.Sparsify WidthK WidthK.Prog CountKSat CountKSatRate SparsificationLemma.Cal
variable {k n : ℕ} {ε : ℚ} {φ : PFml}
end SparsificationLemma.StepSparsify


