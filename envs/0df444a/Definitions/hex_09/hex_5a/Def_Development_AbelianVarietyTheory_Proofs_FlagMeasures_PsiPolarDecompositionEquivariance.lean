-- Prove2me | Definitions.hex_09.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiPolarDecompositionEquivariance
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiPolarDecompositionEquivariance
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T14:33:18.593877+00:00
-- url     : https://prove2.me/theorems/095af7f6-b4b5-586c-b7a3-420f3c0b56ce
-- title:
--   Psi Polar Decomposition Equivariance
-- statement:
--   Definitions and structural lemmas for Psi Polar Decomposition Equivariance, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PsiPolarDecompositionEquivariance.lean

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_eb.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiHolomorphicNearPositiveMatricesAtOneStatement
import Definitions.hex_e1.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiComplexifiedKEquivarianceStatement
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants
open scoped ComplexOrder
noncomputable section
namespace GlobalTheory.Dec.PsiPolarProof
variable {n : ℕ}
end GlobalTheory.Dec.PsiPolarProof


