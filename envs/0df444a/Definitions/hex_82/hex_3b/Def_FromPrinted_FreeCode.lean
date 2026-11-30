-- Prove2me | Definitions.hex_82.hex_3b.Def_FromPrinted_FreeCode
-- name    : FromPrinted_FreeCode
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-05T12:13:52.054828+00:00
-- url     : https://prove2.me/theorems/823ba8c6-862c-4aa2-b8f0-bd65da4fb5ed
-- title:
--   Free Code
-- statement:
--   Definitions and structural lemmas for Free Code, from Anthropic’s pinned ETH development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/FromPrinted/FreeCode.lean

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_2c.hex_67.Def_FromPrinted_SatDefs
import Definitions.hex_8e.hex_7e.Def_FromPrinted_Core
import Definitions.hex_26.hex_0e.Def_FreeCode_Reader
import Definitions.hex_74.hex_a1.Def_FreeCode_ReaderCert
import Definitions.hex_e0.hex_59.Def_FreeCode_Random
import Definitions.hex_e2.hex_30.Def_FreeCode_Tied
import Definitions.hex_91.hex_3d.Def_FreeCode_Main
import Definitions.hex_8c.hex_0c.Def_SplitSat_Walk
import Definitions.hex_ac.hex_83.Def_SplitSat_Cert
import Definitions.hex_ab.hex_97.Def_SplitSat_Main
import Definitions.hex_a7.hex_41.Def_SparsifyWidthK_Poly_Sparsify
import Mathlib.Tactic
import Theorems.hex_cb.hex_04.Thm_SplitSat_endFrom
import Theorems.hex_fd.hex_0c.Thm_SplitSat_eth_and_seth_false
import Theorems.hex_be.hex_28.Thm_SplitSat_stSATsplit
import Theorems.hex_b3.hex_8a.Thm_SplitSat_stTiedTM
import Theorems.hex_10.hex_ef.Thm_SplitSat_stTiedThreeTM

set_option autoImplicit false
section
section
@[expose] section
section
open Groundwork Groundwork.Prog WidthK.Prog UniformInK Paper FreeCode SatFree
open SplitSat hiding core3 StCore3Eq StCore3 SATsplit StSATsplit StTiedTM StTiedThreeTM ThreeSatStatement stSATsplit stTiedTM stTiedThreeTM endFrom eth_and_seth_false
open FromPrinted.SplitSat
open scoped NNReal ENNReal
namespace FromPrinted.FreeCode
end FromPrinted.FreeCode
end


