-- Prove2me | Definitions.hex_57.hex_4f.Def_QuantumInfo_ForMathlib_Tactic_Commutes_Attribute
-- name    : QuantumInfo_ForMathlib_Tactic_Commutes_Attribute
-- status  : Definition
-- author  : @scuba8684
-- created : 2026-11-30T03:25:19.551434+00:00
-- url     : https://prove2.me/theorems/574fed48-b229-5830-a469-bf79c1bcb200
-- title:
--   Commutativity rules for matrix proofs
-- statement:
--   An Aesop rule set for commutativity goals arising in calculations with matrices and Hermitian matrices.
-- source:
--   https://github.com/leanprover-community/physlib/blob/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/QuantumInfo/ForMathlib/Tactic/Commutes/Attribute.lean#L1-L21

import Aesop.Frontend.Basic
import Aesop.Frontend.Command

/-
Copyright (c) 2026 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg
-/

/-!
# Commutes Rule Set

This module defines the `Commutes` Aesop rule set which is used by the
`commutes` tactic. Aesop rule sets only become visible once the file in which
they're declared is imported, so we must put this declaration into its own file.
-/

@[expose] public section

declare_aesop_rule_sets [Commutes] (default := false)


