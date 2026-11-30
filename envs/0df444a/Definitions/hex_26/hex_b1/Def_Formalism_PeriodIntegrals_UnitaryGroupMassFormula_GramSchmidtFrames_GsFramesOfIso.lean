-- Prove2me | Definitions.hex_26.hex_b1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_GsFramesOfIso
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_GsFramesOfIso
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T13:07:10.56024+00:00
-- url     : https://prove2.me/theorems/26b17393-b052-5bdf-ba89-3dcdc938a841
-- title:
--   Gs Frames Of Iso
-- statement:
--   Definitions and structural lemmas for Gs Frames Of Iso, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/GsFramesOfIso.lean

import Definitions.hex_70.hex_e9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_FixOfPos
import Theorems.hex_c2.hex_61.Thm_Formalism_FourierDecayAlt_P_G3_aux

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
def IsoCore : Prop :=
  ∀ (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ), 1 ≤ k → 1 ≤ r → C2.StdZ k r z → C2.StdZ k r z' →
    ∀ D0 : GfBaseD k r z z', ∀ y ∈ gfSig D0, ∀ α ∈ UWset k r z, ∀ β ∈ UWset k r z',
      α *ᵥ D0.nu = D0.nu → β⁻¹ *ᵥ D0.nu' = D0.nu' → (∀ u ∈ D0.U0, α *ᵥ (β *ᵥ u) = u) →
      ∃ m ∈ C2.N0set k r z, ∃ m' ∈ C2.N0set k r z', α * (m⁻¹ * y * m') * β = y
section aux
variable {k r : ℕ}
end aux
end PI.UnitaryGroupMassFormula.GsFr


