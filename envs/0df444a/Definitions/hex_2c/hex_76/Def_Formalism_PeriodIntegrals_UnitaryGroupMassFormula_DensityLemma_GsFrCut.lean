-- Prove2me | Definitions.hex_2c.hex_76.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_GsFrCut
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_GsFrCut
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T12:00:16.086851+00:00
-- url     : https://prove2.me/theorems/2c7656ad-cd5a-56c0-8862-a516702110e3
-- title:
--   Gs Fr Cut
-- statement:
--   Definitions and structural lemmas for Gs Fr Cut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DensityLemma/GsFrCut.lean

import Definitions.hex_0a.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PGsWitt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
namespace PI.UnitaryGroupMassFormula.DLm.Gram
def GsSliceP : Prop :=
  ∀ (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ), 1 ≤ k → 1 ≤ r → C2.StdZ k r z → C2.StdZ k r z' →
  ∃ S : Set (B.Mat k r),
    (∀ y ∈ S, ∀ n ∈ Nset k r, ∀ n' ∈ Nset k r, n * y * n' ∈ S) ∧
    (∀ y ∈ S, ∀ α ∈ UWset k r z, ∀ β ∈ UWset k r z', α * y * β ∈ S → Rel z z' y (α * y * β)) ∧
    (∀ g₀ ∈ B.GV k r, 0 < Gf k r z z' g₀ → ∃ (O : Set (B.Mat k r)) (Fl : B.Mat k r → B.Mat k r × B.Mat k r),
      IsOpen O ∧ g₀ ∈ O ∧ ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Fl O ∧
      ∀ g ∈ O, g ∈ B.GV k r → 0 < Gf k r z z' g →
        (Fl g).1 ∈ UWset k r z ∧ (Fl g).2 ∈ UWset k r z' ∧ (Fl g).1 * g * (Fl g).2 ∈ S)
end PI.UnitaryGroupMassFormula.DLm.Gram


