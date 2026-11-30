-- Prove2me | Definitions.hex_04.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_LocFactor
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_LocFactor
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T11:09:56.743365+00:00
-- url     : https://prove2.me/theorems/046d4579-fb75-4664-9eab-79ae9fb8abb3
-- title:
--   Loc Factor
-- statement:
--   Definitions and structural lemmas for Loc Factor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/LocFactor.lean

import Mathlib
import Definitions.hex_ae.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_TopNilDefs
import Definitions.hex_bd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteMaximalSpectrumOfFiniteOfIsLocalRing
import Definitions.hex_91.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueAlgEquivOfCompatibleQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter UpperTheory.V.AlgebraTools
open scoped TensorProduct


