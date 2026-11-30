-- Prove2me | Definitions.hex_35.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProdTsumEqTsumIndicatorEnnreal
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProdTsumEqTsumIndicatorEnnreal
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T11:59:56.766004+00:00
-- url     : https://prove2.me/theorems/35c601b4-8308-4827-96af-0a992389ebcb
-- title:
--   Prod Tsum Eq Tsum Indicator Ennreal
-- statement:
--   Definitions and structural lemmas for Prod Tsum Eq Tsum Indicator Ennreal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ProdTsumEqTsumIndicatorEnnreal.lean

import Mathlib
import Definitions.hex_66.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumTupleProdOfSummableNormComplex
import Definitions.hex_a9.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TsumExpNegAbsIntLtTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open scoped ENNReal
namespace GlobalTheory.EulerSum
variable {I X : Type} [Zero X]
noncomputable def ofFinset (S : Finset I) (y : S → X) : I →₀ X := by
  classical
  exact Finsupp.onFinset S (fun i => if h : i ∈ S then y ⟨i, h⟩ else 0) (by
    intro i hi; by_contra h; exact hi (dif_neg h))
end GlobalTheory.EulerSum


