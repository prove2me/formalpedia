-- Prove2me | solution 1 for FD1D.V5.hierarchicalPolicy_resourceGuarantees
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T11:08:59.634875+00:00
-- url     : https://prove2.me/submissions/e959c51d-b780-42f5-9dc3-72f8891e2d30

import Definitions.hex_18.hex_63.Def_FD1D_V5_Parameters
import Definitions.hex_a9.hex_00.Def_FD1D_V5_Complexity
import Theorems.hex_2e.hex_fa.Thm_FD1D_V5_hierarchicalMemoryCount_le_five_mul
import Theorems.hex_69.hex_7d.Thm_FD1D_V5_hierarchicalOperationCount_cast_le_log
import Theorems.hex_30.hex_c1.Thm_FD1D_V5_hierarchicalOperationCount_isBigO_log
import Theorems.hex_d6.hex_3e.Thm_FD1D_V5_hierarchicalMemoryCount_isBigO_linear

set_option autoImplicit true
open FD1D FD1D.V5
noncomputable section
open Filter Asymptotics
namespace FD1D.V5
theorem _root_.solution :
    HierarchicalResourceGuarantees where
  operationsExplicit := hierarchicalOperationCount_cast_le_log
  memoryExplicit := hierarchicalMemoryCount_le_five_mul
  operationsAsymptotic := hierarchicalOperationCount_isBigO_log
  memoryAsymptotic := hierarchicalMemoryCount_isBigO_linear
end FD1D.V5
