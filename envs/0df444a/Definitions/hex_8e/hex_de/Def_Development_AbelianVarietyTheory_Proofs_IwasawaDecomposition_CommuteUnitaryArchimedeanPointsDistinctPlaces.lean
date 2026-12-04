-- Prove2me | Definitions.hex_8e.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CommuteUnitaryArchimedeanPointsDistinctPlaces
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CommuteUnitaryArchimedeanPointsDistinctPlaces
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T09:30:05.897624+00:00
-- url     : https://prove2.me/theorems/8ede5e50-5546-5ede-8525-be6ea0288152
-- title:
--   Commute Unitary Archimedean Points Distinct Places
-- statement:
--   Definitions and structural lemmas for Commute Unitary Archimedean Points Distinct Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CommuteUnitaryArchimedeanPointsDistinctPlaces.lean

import Mathlib
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU
namespace GlobalTheory.UnitaryBC
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
end GlobalTheory.UnitaryBC


