-- Prove2me | Definitions.hex_60.hex_28.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_RelIndexUH
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_RelIndexUH
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T19:44:57.777251+00:00
-- url     : https://prove2.me/theorems/60287071-a41b-54f3-9669-e100a8b54871
-- title:
--   Rel Index UH
-- statement:
--   Definitions and structural lemmas for Rel Index UH, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/RelIndexUH.lean

import Definitions.hex_6a.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_AlgebraMapIntMemIntAd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.IwaMeasEx.MFI
open NumberField
open scoped TensorProduct nonZeroDivisors Pointwise
open Formalism.MainNotions.S Formalism.L2.S.S7.GLOne PI.IwaMeasEx.Nrm
variable (I : AutInst)
def oH : AddSubgroup (AEf I) := (IntAf I.F I.E).toAddSubgroup
def uH (u : AEf I) : AddSubgroup (AEf I) := (oH I).map (AddMonoidHom.mulLeft u)
def aI (u : (AEf I)ˣ) : Ideal (𝓞 I.E) := Submodule.comap (Algebra.linearMap (𝓞 I.E) I.E) (cid I u)
end PI.IwaMeasEx.MFI
end


