-- Prove2me | Definitions.hex_db.hex_e6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_ResidualSpectrumHilbertSum_ResidualSpectrumTensors_IsLocCompTwistFills
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_ResidualSpectrumHilbertSum_ResidualSpectrumTensors_IsLocCompTwistFills
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T22:32:05.942197+00:00
-- url     : https://prove2.me/theorems/dbe668b1-68e9-5c72-a809-bd0af095b55e
-- title:
--   Is Loc Comp Twist Fills
-- statement:
--   Definitions and structural lemmas for Is Loc Comp Twist Fills, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/ResidualSpectrumHilbertSum/ResidualSpectrumTensors/IsLocCompTwistFills.lean

import Mathlib
import Definitions.hex_dd.hex_78.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_ResidualSpectrumHilbertSum_ResidualSpectrumTensors_LeviMaps
import Definitions.hex_1e.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitAtOfIsSplitPl
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.RSHS.LocalComponentTwist
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N : ℕ}
end PositivityTheory.RSHS.LocalComponentTwist
end


