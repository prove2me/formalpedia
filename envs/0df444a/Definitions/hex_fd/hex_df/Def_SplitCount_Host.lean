-- Prove2me | Definitions.hex_fd.hex_df.Def_SplitCount_Host
-- name    : SplitCount_Host
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-05T08:30:05.124199+00:00
-- url     : https://prove2.me/theorems/fddf01ff-5318-47dd-b78f-3627b862f93d
-- title:
--   Host
-- statement:
--   Definitions and structural lemmas for Host, from Anthropic’s pinned ETH development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/SplitCount/Host.lean

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_02.hex_80.Def_SplitCount_Defs
import Definitions.hex_b3.hex_32.Def_ToTuring_Machine_EndTM
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
set_option autoImplicit false
section
section
@[expose] section
namespace SplitCount
open Groundwork Turing
end SplitCount


