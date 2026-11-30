-- Prove2me | Definitions.hex_0c.hex_03.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CongruenceGainBound_SubstitutionBound
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CongruenceGainBound_SubstitutionBound
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T14:02:23.346101+00:00
-- url     : https://prove2.me/theorems/0c031e42-15c9-5433-a089-1aa924297c6d
-- title:
--   Substitution Bound
-- statement:
--   Definitions and structural lemmas for Substitution Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CongruenceGainBound/SubstitutionBound.lean

import Definitions.hex_83.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CongruenceGainBound_Struct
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
section Int
variable {σ τ Kc : Type} [Field Kc] (Oc : Subring Kc)
def IntP (x : MvPolynomial τ Kc) : Prop := ∀ m, MvPolynomial.coeff m x ∈ Oc
end Int
end PI.UnitaryGroupMassFormula.PadicGainBound


