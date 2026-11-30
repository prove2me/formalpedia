-- Prove2me | Definitions.hex_e8.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothVectorsLieIff
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothVectorsLieIff
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T03:57:10.645908+00:00
-- url     : https://prove2.me/theorems/e81a6ab9-5926-5142-8ae2-16352881b56d
-- title:
--   Smooth Vectors Lie Iff
-- statement:
--   Definitions and structural lemmas for Smooth Vectors Lie Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SmoothVectorsLieIff.lean

import Mathlib
import Definitions.hex_f6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LinMulti
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_46.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ISmulOneMemUnitaryLie
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.MainNotions.S GlobalTheory.Ell Filter
open scoped InnerProductSpace ContDiff Topology
namespace GlobalTheory.SmChart
variable {n : ℕ}
def oneProd {d : ℕ} (Y : Fin d → Matrix (Fin n) (Fin n) ℂ) (t : Fin d → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  (List.ofFn fun i => NormedSpace.exp (t i • Y i)).prod
def lieSub (G : Matrix (Fin n) (Fin n) ℂ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ) :=
  GlobalTheory.UnitaryLieAlgebra.unitaryLie G
section Op
attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
def cay (g : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ := (1 + 1) * Ring.inverse (g + 1) * (g - 1)
def lin {d : ℕ} (Y : Fin d → Matrix (Fin n) (Fin n) ℂ) : (Fin d → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  ∑ i, (ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ).smulRight (Y i)
end Op
section Sup
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
def idOp : @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) (Matrix (Fin n) (Fin n) ℂ) _ _
    (Matrix (Fin n) (Fin n) ℂ) (Matrix.linftyOpNormedAddCommGroup).toUniformSpace.toTopologicalSpace _ _
    (Matrix.linftyOpNormedSpace (R := ℝ)).toModule :=
  { toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl, cont := continuous_id }
def idOp' : @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) (Matrix (Fin n) (Fin n) ℂ)
    (Matrix.linftyOpNormedAddCommGroup).toUniformSpace.toTopologicalSpace _
    (Matrix (Fin n) (Fin n) ℂ) _ _ (Matrix.linftyOpNormedSpace (R := ℝ)).toModule _ :=
  { toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl, cont := continuous_id }
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
end Sup
end GlobalTheory.SmChart


