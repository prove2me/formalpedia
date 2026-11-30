-- Prove2me | Definitions.hex_12.hex_27.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CasimirDiagonalSum
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CasimirDiagonalSum
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T13:35:44.43305+00:00
-- url     : https://prove2.me/theorems/1227fb7a-cd6c-5d72-97f1-f1713354d61c
-- title:
--   Casimir Diagonal Sum
-- statement:
--   Definitions and structural lemmas for Casimir Diagonal Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/CasimirDiagonalSum.lean

import Mathlib
import Definitions.hex_47.hex_f9.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_AdmissibleOfIwasawa
import Definitions.hex_32.hex_12.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuantumDeterminantEigenvalue
import Definitions.hex_43.hex_3e.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_CasimirScalarOfCapelliDeterminantEigenvalueImpor
import Definitions.hex_a2.hex_65.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_IsSimpleFam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory.Zuck BranchingSupport Matrix Finset
open scoped InnerProductSpace Kronecker
noncomputable section
namespace GlobalTheory.CompanionTheory.CasimirDS
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData
variable {k r : ℕ}
end GlobalTheory.CompanionTheory.CasimirDS
end


