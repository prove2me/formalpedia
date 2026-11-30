-- Prove2me | Definitions.hex_b1.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CongruenceGainBound_AddPreservesExpCongruence
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CongruenceGainBound_AddPreservesExpCongruence
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T14:39:57.338921+00:00
-- url     : https://prove2.me/theorems/b114e955-2aaa-53d5-bff0-c9803d0d7e8d
-- title:
--   Add Preserves Exp Congruence
-- statement:
--   Definitions and structural lemmas for Add Preserves Exp Congruence, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CongruenceGainBound/AddPreservesExpCongruence.lean

import Definitions.hex_0c.hex_03.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CongruenceGainBound_SubstitutionBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.KernelEntryData Finset
open Formalism.MainNotions.G hiding al g0 gam lg rho
namespace PI.UnitaryGroupMassFormula.PadicGainBound
section Agree
variable {σ A : Type} [CommRing A]
def Agree (D : ℕ) (F G : MvPowerSeries σ A) : Prop :=
  ∀ n : σ →₀ ℕ, n.degree ≤ D → MvPowerSeries.coeff n F = MvPowerSeries.coeff n G
end Agree
section Gen
variable {σ τ ι Kc : Type} [Field Kc] (p : ℕ) (Oc : Subring Kc) (T : ι → MvPowerSeries σ (MvPolynomial τ Kc))
end Gen
end PI.UnitaryGroupMassFormula.PadicGainBound


