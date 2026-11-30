-- Prove2me | Definitions.hex_0d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianNormFibreMeasureEqPolarCoordinates
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianNormFibreMeasureEqPolarCoordinates
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T12:57:51.073874+00:00
-- url     : https://prove2.me/theorems/0d0d4c01-0590-4a26-8c87-936c9bdff9d7
-- title:
--   Hermitian Norm Fibre Measure Eq Polar Coordinates
-- statement:
--   Definitions and structural lemmas for Hermitian Norm Fibre Measure Eq Polar Coordinates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/HermitianNormFibreMeasureEqPolarCoordinates.lean

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_29.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousMatrixEntryAbsSum
import Definitions.hex_42.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LintegralComplexEqLintegralSqrtMulExp
import Definitions.hex_c6.hex_61.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFibreFamilyEqAtContinuityPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FibrePolar
open MeasureTheory Matrix Filter Topology Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.PerpendicularEmbedding
  GlobalTheory.CompactDualQuot
open scoped ENNReal NNReal
variable {P Q P' Q' : ℕ}
def glue (e : Option (Fin P' ⊕ Fin Q') ≃ (Fin P ⊕ Fin Q)) (p : ℂ × Sp P' Q') : Sp P Q :=
  fun i => (e.symm i).elim p.1 p.2
def pt (e : Option (Fin P' ⊕ Fin Q') ≃ (Fin P ⊕ Fin Q)) (a : ℝ × (ℝ × Sp P' Q')) : Sp P Q :=
  glue e ((Real.sqrt (sg (e none) * (a.1 - qf a.2.2)) : ℂ) *
    Complex.exp ((a.2.1 : ℂ) * Complex.I), a.2.2)
def base (P' Q' : ℕ) : Measure (ℝ × Sp P' Q') :=
  ((volume : Measure ℝ).restrict (Set.Ioo (-Real.pi) Real.pi)).prod volume
def fam (e : Option (Fin P' ⊕ Fin Q') ≃ (Fin P ⊕ Fin Q)) (t : ℝ) : Measure (Sp P Q) :=
  ((2 : ℝ≥0∞) ^ (P' + Q')) •
    ((base P' Q').map fun p => pt e (t, p)).restrict {y | y (e none) ≠ 0}
end GlobalTheory.FibrePolar


