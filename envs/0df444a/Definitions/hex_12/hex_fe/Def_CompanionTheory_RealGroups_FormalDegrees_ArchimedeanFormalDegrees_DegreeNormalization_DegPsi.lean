-- Prove2me | Definitions.hex_12.hex_fe.Def_CompanionTheory_RealGroups_FormalDegrees_ArchimedeanFormalDegrees_DegreeNormalization_DegPsi
-- name    : CompanionTheory_RealGroups_FormalDegrees_ArchimedeanFormalDegrees_DegreeNormalization_DegPsi
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-30T15:58:24.730454+00:00
-- url     : https://prove2.me/theorems/12fedafa-e611-5ba6-b686-0978b898f2df
-- title:
--   Deg Psi
-- statement:
--   Definitions and structural lemmas for Deg Psi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/FormalDegrees/ArchimedeanFormalDegrees/DegreeNormalization/DegPsi.lean

import Definitions.hex_50.hex_86.Def_CompanionTheory_RealGroups_FormalDegrees_ArchimedeanFormalDegrees_HlamStable
import Definitions.hex_47.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdegTransfer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped InnerProductSpace
namespace CompanionTheory.RgFd
open ReciprocityTheory.ChartRestriction.DS
end CompanionTheory.RgFd


