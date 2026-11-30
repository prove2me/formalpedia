-- Prove2me | Definitions.hex_e5.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ModulusInduction_IsCompactSubgroupOf
-- name    : Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ModulusInduction_IsCompactSubgroupOf
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T14:50:34.890686+00:00
-- url     : https://prove2.me/theorems/e558970f-7d6e-54c0-a9e9-675d22a50c7f
-- title:
--   Is Compact Subgroup Of
-- statement:
--   Definitions and structural lemmas for Is Compact Subgroup Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/OrbitIntegrals/ModulusInduction/IsCompactSubgroupOf.lean

import Definitions.hex_9a.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ModulusInduction_PieceCount
import Theorems.hex_4f.hex_00.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_contSMul
import Theorems.hex_13.hex_eb.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_contSMulH
import Theorems.hex_14.hex_81.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_lcH
import Theorems.hex_80.hex_b3.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_lcSp
import Theorems.hex_99.hex_d7.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_scH
import Theorems.hex_ae.hex_68.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_t2Sp
import Theorems.hex_69.hex_66.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_tdH
import Theorems.hex_81.hex_6e.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_tdSp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic.Whittaker MulAction
open scoped Pointwise
namespace PositivityTheory.RgUd.T.Nil.Orb.BStep
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Orb
set_option linter.unusedSectionVars false
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
attribute [local instance] t2Sp lcSp tdSp contSMul lcH tdH scH contSMulH
end PositivityTheory.RgUd.T.Nil.Orb.BStep


