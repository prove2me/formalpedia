-- Prove2me | Definitions.hex_20.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsInvertibleIdealIndex
-- name    : GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsInvertibleIdealIndex
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T01:10:27.116271+00:00
-- url     : https://prove2.me/theorems/20aa70c8-ca73-43f0-a22a-71243be649bd
-- title:
--   Statements Invertible Ideal Index
-- statement:
--   Definitions and structural lemmas for Statements Invertible Ideal Index, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/StatementsInvertibleIdealIndex.lean

import Mathlib
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open NumberField
noncomputable section
def InvertibleIdealIndex.Statement : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (B : Subring L) (M : AddSubgroup L) (ι : Type) [Fintype ι]
    (a : ι → L),
    Module.Finite ℤ B →
    (∀ b ∈ B, ∀ z ∈ M, b * z ∈ M) →
    (∀ i, a i ∈ M) →
    (∀ i, ∃ c ∈ B, c ≠ 0 ∧ c * a i ∈ B) →
    (∀ m : Ideal B, m.IsMaximal → ∃ i, ∀ z ∈ M, ∃ b c : B, b ∉ m ∧ (b : L) * z = c * a i) →
      (Module.finrank ℚ L : ℝ) * Real.log (genIndex M B.toAddSubgroup) =
        (Module.finrank ℤ B : ℝ) *
          Real.log (genIndex (Submodule.span (𝓞 L) (Set.range a)).toAddSubgroup
            (1 : Submodule (𝓞 L) L).toAddSubgroup)
end
end GroundTheory.Heights₂.Heights


