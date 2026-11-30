-- Prove2me | Definitions.hex_52.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMonodromyEqLeadingCoeffBreuilKisinDescent
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMonodromyEqLeadingCoeffBreuilKisinDescent
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T15:10:16.156743+00:00
-- url     : https://prove2.me/theorems/52b605e9-0373-5e73-8456-d9bfb8246713
-- title:
--   Exists Monodromy Eq Leading Coeff Breuil Kisin Descent
-- statement:
--   Definitions and structural lemmas for Exists Monodromy Eq Leading Coeff Breuil Kisin Descent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsMonodromyEqLeadingCoeffBreuilKisinDescent.lean

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_11.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SmulPowMemSpanPowSmulTop
import Definitions.hex_e6.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinDescentOperatorPreservesLatticeStatement
import Definitions.hex_0d.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinIntegralityComputationStatement
import Definitions.hex_f1.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyMemRangeOfInvariantVectorStatement
import Definitions.hex_d6.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinZetaFineBoundSecondBasisStatement
import Definitions.hex_88.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMemTameDescentClassEqOfPowMemStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.BK
namespace GlobalTheory.Proof.exists_monodromy_eq_leadingCoeff_breuilKisinDescent
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Fact l.Prime]
  [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a] {η H : ℕ}
end GlobalTheory.Proof.exists_monodromy_eq_leadingCoeff_breuilKisinDescent


