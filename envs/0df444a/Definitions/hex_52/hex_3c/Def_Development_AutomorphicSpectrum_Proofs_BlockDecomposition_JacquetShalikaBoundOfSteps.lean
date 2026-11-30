-- Prove2me | Definitions.hex_52.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetShalikaBoundOfSteps
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetShalikaBoundOfSteps
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-30T15:52:17.953173+00:00
-- url     : https://prove2.me/theorems/523cfbe9-15f6-57fb-a64c-fdf2934eb08c
-- title:
--   Jacquet Shalika Bound Of Steps
-- statement:
--   Definitions and structural lemmas for Jacquet Shalika Bound Of Steps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetShalikaBoundOfSteps.lean

import Mathlib
import Definitions.hex_32.hex_4d.Def_P2M_Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_lift_levelP_alt__5bbeee27cb21a42c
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
open NumberField IsDedekindDomain MeasureTheory GlobalTheory.CuspRep GlobalTheory.LFun PositivityTheory.JacquetShalikaLocal
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.CompanionTheory.SatakeBound
end GlobalTheory.CompanionTheory.SatakeBound
end


