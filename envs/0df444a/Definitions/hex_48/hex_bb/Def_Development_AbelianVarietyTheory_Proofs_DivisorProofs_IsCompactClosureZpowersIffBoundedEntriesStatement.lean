-- Prove2me | Definitions.hex_48.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactClosureZpowersIffBoundedEntriesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactClosureZpowersIffBoundedEntriesStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T18:53:14.554482+00:00
-- url     : https://prove2.me/theorems/48bb048f-eb84-5365-b902-79c640cd93ed
-- title:
--   Is Compact Closure Zpowers Iff Bounded Entries Statement
-- statement:
--   Definitions and structural lemmas for Is Compact Closure Zpowers Iff Bounded Entries Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCompactClosureZpowersIffBoundedEntriesStatement.lean

import Mathlib
import Definitions.hex_8f.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactClosureZpowersIffBoundedEntries
import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_55.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceKappaOrbitalUnitEqSignedLatticeSumImpo
import Definitions.hex_08.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelLat
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmField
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


