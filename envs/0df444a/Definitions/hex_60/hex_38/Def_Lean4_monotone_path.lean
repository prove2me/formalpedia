-- Prove2me | Definitions.hex_60.hex_38.Def_Lean4_monotone_path
-- name    : Lean4_monotone_path
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T06:07:31.67055+00:00
-- url     : https://prove2.me/theorems/6038650e-fcd9-59d5-925a-f5d8314c6dfc
-- title:
--   monotone path
-- statement:
--   Definitions and structural lemmas for monotone path, from Arthur742Ramos, adapted with directed-topology helpers by Basold, Bruin, and Lawson (Arthur742Ramos/classical-svk-lean; see pinned Apache-2.0 LICENSE and PROVENANCE.md)'s pinned Classical Seifert-van Kampen theorem for the fundamental groupoid development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/monotone_path.lean

import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Homotopy.Basic
set_option autoImplicit true
open scoped unitInterval


