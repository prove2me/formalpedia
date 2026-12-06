-- Prove2me | Definitions.hex_14.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactPartCentralizerIffIntegralUnitsOfModel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactPartCentralizerIffIntegralUnitsOfModel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T20:13:16.452015+00:00
-- url     : https://prove2.me/theorems/14a0f56f-7edd-5c23-b723-48f9bdb03cd0
-- title:
--   Compact Part Centralizer Iff Integral Units Of Model
-- statement:
--   Definitions and structural lemmas for Compact Part Centralizer Iff Integral Units Of Model, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactPartCentralizerIffIntegralUnitsOfModel.lean

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_55.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceKappaOrbitalUnitEqSignedLatticeSumImpo
import Definitions.hex_08.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelLat
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmField
import Definitions.hex_48.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactClosureZpowersIffBoundedEntriesStatement
import Definitions.hex_11.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralMatrixIffBoundedPowersStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.UnitLemma GlobalTheory.InertUnitOrb
noncomputable section
namespace GlobalTheory.InertUnitOrb
end GlobalTheory.InertUnitOrb


