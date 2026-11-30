-- Prove2me | Definitions.hex_64.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiEntriesRealAnalytic
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiEntriesRealAnalytic
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T06:57:46.720057+00:00
-- url     : https://prove2.me/theorems/6445d8f4-c542-4441-ae90-864555ec1d53
-- title:
--   Psi Entries Real Analytic
-- statement:
--   Definitions and structural lemmas for Psi Entries Real Analytic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PsiEntriesRealAnalytic.lean

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_eb.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiHolomorphicNearPositiveMatricesAtOneStatement
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Formalism.MainNotions.S Formalism.REAL
open scoped InnerProductSpace ComplexOrder ContDiff Topology Matrix.Norms.L2Operator MatrixOrder
noncomputable section
namespace GlobalTheory.Dec.PsiAn
variable {n : ℕ}
def projJ (ε : Fin n → Bool) (y : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (1 / 2 : ℂ) • (y + Jm ε * y * Jm ε)
def ofL (n : ℕ) : (Fin n → Fin n → ℂ) ≃L[ℂ] Matrix (Fin n) (Fin n) ℂ :=
  (Matrix.ofLinearEquiv ℂ).toContinuousLinearEquiv
end GlobalTheory.Dec.PsiAn
namespace GlobalTheory.Dec
open PsiAn
end GlobalTheory.Dec


