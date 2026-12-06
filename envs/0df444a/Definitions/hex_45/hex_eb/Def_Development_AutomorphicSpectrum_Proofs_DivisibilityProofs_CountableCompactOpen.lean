-- Prove2me | Definitions.hex_45.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CountableCompactOpen
-- name    : Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CountableCompactOpen
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T21:09:34.649227+00:00
-- url     : https://prove2.me/theorems/45eb3672-ae0c-5e7f-9b22-76158b1436c1
-- title:
--   Countable Compact Open
-- statement:
--   Definitions and structural lemmas for Countable Compact Open, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/CountableCompactOpen.lean

import Mathlib
import Definitions.hex_b0.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_PureEqPureA
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open scoped TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.CompanionTheory.Ar.RT.Inj
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.RT.Inj.Rank
end GlobalTheory.CompanionTheory.Ar.RT.Inj.Rank
end


