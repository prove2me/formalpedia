-- Prove2me | Definitions.hex_6f.hex_f3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CongruenceGainBound_TopsChoicePartA
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CongruenceGainBound_TopsChoicePartA
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T15:30:39.614421+00:00
-- url     : https://prove2.me/theorems/6ff3346f-0666-54a7-ab45-a873db8abdea
-- title:
--   Tops Choice Part A
-- statement:
--   Definitions and structural lemmas for Tops Choice Part A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CongruenceGainBound/TopsChoicePartA.lean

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
namespace PI.UnitaryGroupMassFormula.PadicGainBound.LeadingTermValuation
open PI.UnitaryGroupMassFormula.PadicGainBound
variable {Kc : Type} [Field Kc] {Sh : Shape}
def Lt (t : UV Sh) (F : MvPowerSeries (AV Sh) (MvPolynomial Sh.FrV Kc)) : MvPowerSeries (AV Sh) (MvPolynomial Sh.FrV Kc) :=
  MvPowerSeries.pderiv (MvPolynomial Sh.FrV Kc) (Sum.inr t) F -
    ∑ a : Fin Sh.r0, MvPowerSeries.C (MvPolynomial.X (⟨t.1, (t.2.1, 0, a)⟩ : Sh.FrV)) *
      MvPowerSeries.pderiv (MvPolynomial Sh.FrV Kc) (Sum.inl ⟨t.1, (t.2.1, a, t.2.2)⟩) F
end PI.UnitaryGroupMassFormula.PadicGainBound.LeadingTermValuation


