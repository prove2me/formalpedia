-- Prove2me | Definitions.hex_29.hex_05.Def_Tower_TowerRuns
-- name    : Tower_TowerRuns
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-04T21:22:33.39198+00:00
-- url     : https://prove2.me/theorems/29050e41-46d7-4c7b-a98f-78683d7fc7b2
-- title:
--   Tower Runs
-- statement:
--   Definitions and structural lemmas for Tower Runs, from Anthropic’s pinned ETH development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/Tower/TowerRuns.lean

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_e4.hex_54.Def_Tower_Chain
import Definitions.hex_fe.hex_27.Def_Tower_Kernel
import Definitions.hex_a5.hex_28.Def_Tower_Runs
set_option autoImplicit false
section
section
@[expose] section
namespace QueryMachines.Tower
open Groundwork
variable {Ctx Q G A : Type} [HasSize Ctx] {P : Spec Ctx Q A} {gl : G → Option A} {wg : G → ℕ} {Sol : QueryMachine (Ctx ⊕ (Q ⊕ G)) A Ctx A} {Inn : QueryMachine (Q ⊕ G) A (Ctx × Q) A}
  {TS : ℕ → ℕ → ℕ → ℕ} {TI : ℕ → ℕ → ℕ} {SS SI SC : ℕ} {c0 : Ctx} {f0 : Q → Option A} {tq : ℕ}
abbrev NSt (Sol : QueryMachine (Ctx ⊕ (Q ⊕ G)) A Ctx A) (Inn : QueryMachine (Q ⊕ G) A (Ctx × Q) A) : Type := (List Ctx × Sol.σ) ⊕ (List Ctx × Inn.σ)
end QueryMachines.Tower


