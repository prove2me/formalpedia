-- Prove2me | Definitions.hex_9b.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_GfEqOfZhat
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_GfEqOfZhat
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T11:39:42.890884+00:00
-- url     : https://prove2.me/theorems/9bef10e9-5d56-5a10-b3ab-4fa7ccbbb041
-- title:
--   Gf Eq Of Zhat
-- statement:
--   Definitions and structural lemmas for Gf Eq Of Zhat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DensityLemma/GfEqOfZhat.lean

import Definitions.hex_b7.hex_b6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFdGramCut
import Definitions.hex_29.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_UnipotentHaarConjInvariant
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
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
def GsWitt : Prop :=
  ∀ (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ), 1 ≤ k → 1 ≤ r → C2.StdZ k r z → C2.StdZ k r z' →
    ∀ g₁ ∈ B.GV k r, ∀ g₂ ∈ B.GV k r, 0 < Gf k r z z' g₁ → Zhat k r z z' g₁ = Zhat k r z z' g₂ →
      ∃ c ∈ UWset k r z, ∃ n ∈ C2.N0set k r z, ∃ n' ∈ C2.N0set k r z', ∃ c' ∈ UWset k r z',
        g₂ = c * (n⁻¹ * g₁ * n') * c'
def GsFrames : Prop :=
  ∀ (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ), 1 ≤ k → 1 ≤ r → C2.StdZ k r z → C2.StdZ k r z' →
  ∃ Fr : B.Mat k r → Set (B.Mat k r × B.Mat k r),
    (∀ g ∈ B.GV k r, 0 < Gf k r z z' g → (Fr g).Nonempty) ∧
    (∀ g ∈ B.GV k r, 0 < Gf k r z z' g → ∀ p ∈ Fr g, p.1 ∈ UWset k r z ∧ p.2 ∈ UWset k r z') ∧
    (∀ g ∈ B.GV k r, 0 < Gf k r z z' g → ∀ n ∈ Nset k r, ∀ n' ∈ Nset k r, Fr (n⁻¹ * g * n') = Fr g) ∧
    (∀ g ∈ B.GV k r, 0 < Gf k r z z' g → ∀ c ∈ UWset k r z, ∀ n ∈ C2.N0set k r z, ∀ n' ∈ C2.N0set k r z',
      ∀ c' ∈ UWset k r z', ∀ p ∈ Fr g, (p.1 * c⁻¹, c'⁻¹ * p.2) ∈ Fr (c * (n⁻¹ * g * n') * c')) ∧
    (∀ g ∈ B.GV k r, 0 < Gf k r z z' g → ∀ p ∈ Fr g, ∀ q ∈ Fr g, Rel z z' (p.1 * g * p.2) (q.1 * g * q.2)) ∧
    (∀ g₀ ∈ B.GV k r, 0 < Gf k r z z' g₀ → ∃ (O : Set (B.Mat k r)) (Fl : B.Mat k r → B.Mat k r × B.Mat k r),
      IsOpen O ∧ g₀ ∈ O ∧ ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Fl O ∧
      ∀ g ∈ O, g ∈ B.GV k r → 0 < Gf k r z z' g → Fl g ∈ Fr g)
section rel
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ}
end rel
end PI.UnitaryGroupMassFormula.DLm.Gram


