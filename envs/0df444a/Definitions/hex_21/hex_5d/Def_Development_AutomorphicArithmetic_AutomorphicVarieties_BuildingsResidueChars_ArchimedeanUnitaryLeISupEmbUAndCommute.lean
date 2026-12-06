-- Prove2me | Definitions.hex_21.hex_5d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ArchimedeanUnitaryLeISupEmbUAndCommute
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ArchimedeanUnitaryLeISupEmbUAndCommute
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T23:01:39.233176+00:00
-- url     : https://prove2.me/theorems/215da354-fa72-5950-bec4-3aff97f27739
-- title:
--   Archimedean Unitary Le ISup Emb UAnd Commute
-- statement:
--   Definitions and structural lemmas for Archimedean Unitary Le ISup Emb UAnd Commute, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ArchimedeanUnitaryLeISupEmbUAndCommute.lean

import Mathlib
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousRetractionOntoUnitaryArchimedean
import Definitions.hex_e5.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightEqOfFinitePartNeBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC Formalism.BasicNotions
open scoped TensorProduct
section
open GlobalTheory.DefU Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
end


