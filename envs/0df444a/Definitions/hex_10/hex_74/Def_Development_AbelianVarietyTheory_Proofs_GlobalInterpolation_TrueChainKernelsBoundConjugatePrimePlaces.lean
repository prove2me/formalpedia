-- Prove2me | Definitions.hex_10.hex_74.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TrueChainKernelsBoundConjugatePrimePlaces
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TrueChainKernelsBoundConjugatePrimePlaces
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-08T04:09:23.919775+00:00
-- url     : https://prove2.me/theorems/10742766-3b74-5657-b9a4-2edf3144d576
-- title:
--   True Chain Kernels Bound Conjugate Prime Places
-- statement:
--   Definitions and structural lemmas for True Chain Kernels Bound Conjugate Prime Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TrueChainKernelsBoundConjugatePrimePlaces.lean

import Mathlib
import Definitions.hex_ff.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MoveStep
import Definitions.hex_ed.hex_56.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SubAddLeSpread
import Definitions.hex_bc.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdmissibleAdjointRationalPointPadicMatrix
import Definitions.hex_6a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemHomAtGmap
import Definitions.hex_13.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RatTermOfRatStep
import Definitions.hex_8d.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RatStepOfChThOk
import Definitions.hex_72.hex_53.Def_Formalism_LocalToGlobal_Columns_TiedAtT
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
open _root_.Formalism.L2.Col
local instance starFields (B : Base) : StarRing B.fields.E := B.fields.starE
end GlobalTheory.LvT.Built.TrueLaws


