-- Prove2me | solution 1 for VariableBound.Paper.together_of
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T04:28:03.592962+00:00
-- url     : https://prove2.me/submissions/c1057f6f-3f93-4293-acb6-bdbfc0f7f775

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_29.hex_9d.Def_MainTheoremFormsStatement
import Definitions.hex_25.hex_0d.Def_VariableBound_Paper_Arith
import Definitions.hex_3a.hex_58.Def_UniformInKStatement
import Definitions.hex_c4.hex_e6.Def_UniformInK_Top_Defs
import Definitions.hex_12.hex_fd.Def_WidthK_Decode
import Definitions.hex_13.hex_b3.Def_VariableBound_Paper_Forms
import Theorems.hex_99.hex_0f.Thm_VariableBound_Paper_corMinIsMainTheorem
import Theorems.hex_2e.hex_e0.Thm_VariableBound_Paper_thmVariablesBFor_of
import Theorems.hex_45.hex_12.Thm_VariableBound_Paper_mainTheoremFor_of

set_option autoImplicit false
section
section
open VariableBound VariableBound.Paper
open MainTheoremForms Turing
open Sat3 (CNF)
namespace VariableBound.Paper
theorem _root_.solution (h : SatM.TargetUniform) : TogetherAllOccur := by
  obtain ⟨M, C, hfin, hN, -, hB⟩ := h
  have h2 : MainTheoremFor M (3 * C) := mainTheoremFor_of hB
  exact ⟨M, 3 * C, hfin, h2, thmVariablesBFor_of hN, (corMinIsMainTheorem M (3 * C)).2 h2⟩
end VariableBound.Paper
