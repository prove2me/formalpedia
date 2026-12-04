-- Prove2me | Definitions.hex_3e.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GelfandInvariantActionSmoothVectorsScalar
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GelfandInvariantActionSmoothVectorsScalar
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T09:28:40.191644+00:00
-- url     : https://prove2.me/theorems/3e13cea1-4b85-5565-85ee-21c9eb22cfb7
-- title:
--   Gelfand Invariant Action Smooth Vectors Scalar
-- statement:
--   Definitions and structural lemmas for Gelfand Invariant Action Smooth Vectors Scalar, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GelfandInvariantActionSmoothVectorsScalar.lean

import Mathlib
import Definitions.hex_13.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfInnerSmooth
import Definitions.hex_0e.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HilbertSchurOfAdjointClosed
import Definitions.hex_b4.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GelfandInvariantCommRightTranslation
import Definitions.hex_9e.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GelfandInvariantActionCommuteUnitaryRepSmoothStatement
import Definitions.hex_47.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchurInnerEqPairClosableNormInvariantStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR.Mult GlobalTheory.SmVec MeasureTheory Matrix Filter
open scoped TensorProduct ContDiff InnerProductSpace Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.SmVec.GelfScalar
section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
def LinAdjOn (D : Submodule ℂ H) (f : H → H) : Prop :=
  (∀ w ∈ D, f w ∈ D) ∧ (∀ v ∈ D, ∀ w ∈ D, f (v + w) = f v + f w) ∧ (∀ (c : ℂ), ∀ w ∈ D, f (c • w) = c • f w) ∧
    ∀ u ∈ D, ∃ u' ∈ D, ∀ w ∈ D, ⟪u, f w⟫_ℂ = ⟪u', w⟫_ℂ
variable {D : Submodule ℂ H}
variable {n : ℕ} {G : Matrix (Fin n) (Fin n) ℂ} {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
end
end GlobalTheory.SmVec.GelfScalar


