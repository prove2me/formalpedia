-- Prove2me | Definitions.hex_ea.hex_87.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BaseVectorTEqOne
-- name    : Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BaseVectorTEqOne
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T22:40:23.348956+00:00
-- url     : https://prove2.me/theorems/ea87dcdb-eed3-51d6-bdd5-4c6de5c6e987
-- title:
--   Base Vector TEq One
-- statement:
--   Definitions and structural lemmas for Base Vector TEq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/BaseVectorTEqOne.lean

import Mathlib
import Definitions.hex_12.hex_62.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PrCloudAddPrNode
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_db.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RhoCompactTwiceEqOfSignBlockOrdered
import Definitions.hex_61.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SchurOrthogonalityIndefiniteUnitaryGroup
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_ba.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HaarUniquenessConjugation
import Theorems.hex_57.hex_70.Thm_Formalism_REAL_rhoStd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Finset Formalism.QuantumDeterminants Formalism.MainNotions.S
open scoped InnerProductSpace ENNReal
noncomputable section
namespace GlobalTheory.Mom.Inh
variable {k r : ℕ}
@[reducible] def uniqueIdxZero : Unique (Idx k r 0) :=
  ⟨⟨⟨∅, rfl⟩⟩, fun I => Subtype.ext (Finset.card_eq_zero.1 I.2)⟩
attribute [local instance] uniqueIdxZero
def detPow (n : ℕ) (m : ℤ) (g : Matrix (Fin n) (Fin n) ℂ) : ℂ →L[ℂ] ℂ :=
  (g.det ^ m) • ContinuousLinearMap.id ℂ ℂ
def lamDet (n : ℕ) (m : ℤ) : Fin n → ℝ := fun a => (m : ℝ) + Formalism.QuantumDeterminants.rhoStd n a
def z0 (k : ℕ) : Fin (2 * 0 + k + 1) → ℂ := bvec (wI k 0 (Fin.last k))
def posW (k : ℕ) (i : Fin k) : Fin (2 * 0 + k + 1) := ⟨i.val, by omega⟩
def piDet (k : ℕ) (m : ℤ) (g : Mat k 0) : ℂ →L[ℂ] ℂ :=
  detPow k m (g.submatrix (posW k) (posW k))
def lamN (N : ℕ) : Fin (2 * 0 + 1 + 1) → ℝ := ![-(N : ℝ) - 1 / 2, -(2 * N : ℝ) - 1 / 2]
end GlobalTheory.Mom.Inh


