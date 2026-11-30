-- Prove2me | Definitions.hex_e0.hex_9f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_MemXspIff
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_MemXspIff
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T12:33:40.814264+00:00
-- url     : https://prove2.me/theorems/e09fd47a-1044-4333-a57f-2c385e58682c
-- title:
--   Mem Xsp Iff
-- statement:
--   Definitions and structural lemmas for Mem Xsp Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/MemXspIff.lean

import Definitions.hex_a9.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_HmSelfRe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
open Matrix
noncomputable section
namespace PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
def SatOm : Prop :=
  ∀ (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ), 1 ≤ k → 1 ≤ r → C2.StdZ k r z → C2.StdZ k r z' →
    ∀ y ∈ B.GV k r, 0 < Gf k r z z' y → ∀ n ∈ Nset k r, ∀ n' ∈ Nset k r,
      omW k r z z' (n * y * n') = omW k r z z' y
def SatOm' : Prop :=
  ∀ (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ), 1 ≤ k → 1 ≤ r → C2.StdZ k r z → C2.StdZ k r z' →
    ∀ y ∈ B.GV k r, 0 < Gf k r z z' y → ∀ n ∈ Nset k r, ∀ n' ∈ Nset k r,
      omW' k r z z' (n * y * n') = omW' k r z z' y
section lemmas
variable {k r : ℕ}
end lemmas
end PI.UnitaryGroupMassFormula.GsFr


