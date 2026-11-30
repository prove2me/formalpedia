-- Prove2me | Definitions.hex_e1.hex_6e.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedLevi
-- name    : GroundTheory_AutomorphicForms_GL2_GJFEInducedLevi
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T15:39:21.837014+00:00
-- url     : https://prove2.me/theorems/e16e9c66-d9d1-56fc-87c7-2c631f09e195
-- title:
--   GJFEInduced Levi
-- statement:
--   Definitions and structural lemmas for GJFEInduced Levi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEInducedLevi.lean

import Mathlib
import Definitions.hex_26.hex_ec.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedParabolic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GroundTheory.Automorphic
namespace GodementJacquet
open Matrix GLnLocal Parabolic Iwasawa Measures MeasureTheory GJMatrix
open scoped NNReal ENNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (levi F n β) W}
def cosetFamily (p : ℤ × (Fin n × Fin n → F)) : Fin n × Fin n → F → ℂ :=
  fun ij => cosetInd (LocalField.valBall F p.1) (p.2 ij)
instance isAddHaarMeasure_matrixMeasure (ψ : AddChar F Circle) :
    (matrixMeasure (LocalField.selfDualMeasure ψ) : Measure (Matrix (Fin n) (Fin n) F)).IsAddHaarMeasure := by
  have : (Measure.pi fun _ : Fin n => LocalField.selfDualMeasure ψ).IsAddHaarMeasure :=
    inferInstance
  have hH : (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n =>
      LocalField.selfDualMeasure ψ : Measure (Fin n → Fin n → F)).IsAddHaarMeasure := inferInstance
  exact hH
omit [IsNonarchimedeanLocalField F] in

instance borelSpace_GL : BorelSpace (GL (Fin n) F) := by
  refine ⟨?_⟩
  have hM : (measurableSpace_matrix : MeasurableSpace (Matrix (Fin n) (Fin n) F)) =
      _root_.borel (Matrix (Fin n) (Fin n) F) := BorelSpace.measurable_eq
  show MeasurableSpace.comap Units.val _ = _
  rw [hM, ← borel_comap, ← (Measures.isOpenEmbedding_val F n).isEmbedding.eq_induced]
end GodementJacquet
end GroundTheory.Automorphic


