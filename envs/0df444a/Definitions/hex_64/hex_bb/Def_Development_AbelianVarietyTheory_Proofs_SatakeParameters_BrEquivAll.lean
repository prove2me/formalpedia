-- Prove2me | Definitions.hex_64.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BrEquivAll
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_BrEquivAll
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T15:22:00.171588+00:00
-- url     : https://prove2.me/theorems/64bb167d-07bb-501b-98d5-18d7a36f04a9
-- title:
--   Br Equiv All
-- statement:
--   Definitions and structural lemmas for Br Equiv All, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/BrEquivAll.lean

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_b4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SplitLastBlockActX
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker NumberField IsDedekindDomain
noncomputable section
namespace GlobalTheory.BranchFormula
open Formalism.L2.Col.Br
end GlobalTheory.BranchFormula


