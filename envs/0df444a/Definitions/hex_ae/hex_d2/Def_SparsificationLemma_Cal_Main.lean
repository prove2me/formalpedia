-- Prove2me | Definitions.hex_ae.hex_d2.Def_SparsificationLemma_Cal_Main
-- name    : SparsificationLemma_Cal_Main
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-04T23:18:41.76287+00:00
-- url     : https://prove2.me/theorems/aed28558-c34a-4e12-a88d-2f95b41bea18
-- title:
--   Main
-- statement:
--   Definitions and structural lemmas for Main, from Anthropic’s pinned ETH development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/sparsification/SparsificationLemma/Cal/Main.lean

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_bb.hex_b5.Def_SparsificationLemma_Cal_Defs
import Definitions.hex_a0.hex_d7.Def_SparsificationLemma_Cal_Beta
import Definitions.hex_37.hex_82.Def_SparsificationLemma_Cal_Facts
import Definitions.hex_3b.hex_ad.Def_SparsificationLemma_One
import Mathlib.Tactic.Linarith
set_option autoImplicit false
section
section
@[expose] section
namespace SparsificationLemma.Cal
open Finset Groundwork Groundwork.Prog Groundwork.Sparsify CountKSat
end SparsificationLemma.Cal


