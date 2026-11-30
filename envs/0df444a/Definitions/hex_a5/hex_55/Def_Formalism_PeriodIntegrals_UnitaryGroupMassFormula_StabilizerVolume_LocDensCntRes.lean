-- Prove2me | Definitions.hex_a5.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensCntRes
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensCntRes
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T15:48:21.909715+00:00
-- url     : https://prove2.me/theorems/a55516c1-1dd9-542a-8f9d-01a87f0a932a
-- title:
--   Loc Dens Cnt Res
-- statement:
--   Definitions and structural lemmas for Loc Dens Cnt Res, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/LocDensCntRes.lean

import Mathlib
import Definitions.hex_37.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_UnifVSpec
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.VolStabS
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
section Res
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
abbrev iO (a : 𝓞 F) : Fv F v := algebraMap F (Fv F v) (algebraMap (𝓞 F) F a)
open Classical in

def appr (x : Fv F v) : 𝓞 F :=
  if h : ∃ a : 𝓞 F, Valued.v (x - iO v a) < 1 then h.choose else 0
def red (x : Fv F v) : 𝓞 F ⧸ v.asIdeal := Ideal.Quotient.mk _ (appr v x)
end Res
section Count
end Count
end PI.VolStabS


