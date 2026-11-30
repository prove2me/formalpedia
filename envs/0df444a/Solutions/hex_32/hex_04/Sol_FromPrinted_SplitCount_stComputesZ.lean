-- Prove2me | solution 1 for FromPrinted.SplitCount.stComputesZ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T09:15:26.220955+00:00
-- url     : https://prove2.me/submissions/4e9ad079-ee11-4033-96b7-952c0b61c92c

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_7d.hex_61.Def_FromPrinted_CountDefs
import Definitions.hex_bb.hex_4e.Def_Printed_End
import Definitions.hex_e8.hex_41.Def_SplitCount_StepOne
import Definitions.hex_06.hex_0b.Def_SplitCount_Main
import Definitions.hex_13.hex_51.Def_SplitCount_Tree
import Definitions.hex_c1.hex_d5.Def_SplitCount_Suffices
import Definitions.hex_c5.hex_80.Def_SplitCount_Cert
import Definitions.hex_fd.hex_df.Def_SplitCount_Host
import Definitions.hex_a9.hex_69.Def_CountKSat_Host
import Definitions.hex_58.hex_79.Def_CountKSat_InOut
import Definitions.hex_54.hex_c1.Def_CountKSat_Poly
import Definitions.hex_75.hex_6e.Def_CountKSat_EndLemmas
import Definitions.hex_aa.hex_6c.Def_Eight_SecPseudocode_Levels
import Definitions.hex_12.hex_fd.Def_WidthK_Decode
import Mathlib.Tactic
import Definitions.hex_d9.hex_49.Def_FromPrinted_Count
import Theorems.hex_4f.hex_1b.Thm_Eight_ViaGrouping_Correct_onFormula
import Theorems.hex_63.hex_db.Thm_Printed_cost_of_bound
import Theorems.hex_11.hex_3a.Thm_Printed_onFormula
import Theorems.hex_f4.hex_fc.Thm_Printed_stGroupingTied
import Theorems.hex_15.hex_7f.Thm_Printed_stOnProcedures


set_option autoImplicit false
section
section
open SplitCount
open FromPrinted FromPrinted.SplitCount
open Groundwork Groundwork.Prog Paper CountKSat Eight Eight.ViaGrouping Occ
open scoped NNReal
namespace FromPrinted.SplitCount
theorem _root_.solution : StComputesZ := by
  intro δ' h0 h1 K M Cc hK2 hK hM
  have hg : 0 < 3 * K ^ 8 := by
    have : 0 < K := by omega
    positivity
  obtain ⟨C₁, hC₁⟩ := Printed.stGroupingTied K (δ' / 12) M Cc hK2 (by positivity) hM
  exact Printed.cost_of_bound h0 h1 hg hK (Printed.onFormula Printed.stOnProcedures hg 3 hC₁)
end FromPrinted.SplitCount
