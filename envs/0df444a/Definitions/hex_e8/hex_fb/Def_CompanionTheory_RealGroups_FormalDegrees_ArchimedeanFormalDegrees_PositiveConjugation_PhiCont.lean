-- Prove2me | Definitions.hex_e8.hex_fb.Def_CompanionTheory_RealGroups_FormalDegrees_ArchimedeanFormalDegrees_PositiveConjugation_PhiCont
-- name    : CompanionTheory_RealGroups_FormalDegrees_ArchimedeanFormalDegrees_PositiveConjugation_PhiCont
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-30T16:00:28.427545+00:00
-- url     : https://prove2.me/theorems/e8fbab0e-8ca1-5bbf-8520-332601fda123
-- title:
--   Phi Cont
-- statement:
--   Definitions and structural lemmas for Phi Cont, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/FormalDegrees/ArchimedeanFormalDegrees/PositiveConjugation/PhiCont.lean

import Definitions.hex_52.hex_ed.Def_CompanionTheory_RealGroups_FormalDegrees_ArchimedeanFormalDegrees_PositiveConjugation_PhiMul
import Definitions.hex_39.hex_56.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_LocalA
import Definitions.hex_7c.hex_cc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ContinuousOnFderivPhiP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped ComplexOrder
namespace CompanionTheory.RgFd
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
end CompanionTheory.RgFd


