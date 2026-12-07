-- Prove2me | Definitions.hex_a9.hex_97.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TrueChainKernelsBoundLevelPrimePlaces
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TrueChainKernelsBoundLevelPrimePlaces
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:34:15.575042+00:00
-- url     : https://prove2.me/theorems/a997d4c3-d0da-50f8-8b80-16886ab199ba
-- title:
--   True Chain Kernels Bound Level Prime Places
-- statement:
--   Definitions and structural lemmas for True Chain Kernels Bound Level Prime Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TrueChainKernelsBoundLevelPrimePlaces.lean

import Mathlib
import Definitions.hex_ff.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MoveStep
import Definitions.hex_b1.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsMulEqOfUnif
import Definitions.hex_4b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PTermOfStd
import Definitions.hex_ed.hex_56.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SubAddLeSpread
import Definitions.hex_13.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RatTermOfRatStep
import Definitions.hex_8d.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RatStepOfChThOk
import Definitions.hex_2e.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KmapOfOkOfVecP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.TrueLaws
noncomputable section
namespace GlobalTheory.LvT.Built.TrueLaws
local instance starHostP (B : Base) : StarRing B.host.E := B.fields.starE
end GlobalTheory.LvT.Built.TrueLaws


