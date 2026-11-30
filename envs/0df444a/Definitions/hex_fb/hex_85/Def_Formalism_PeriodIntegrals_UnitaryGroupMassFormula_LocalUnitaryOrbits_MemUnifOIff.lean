-- Prove2me | Definitions.hex_fb.hex_85.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_MemUnifOIff
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_MemUnifOIff
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T18:33:11.480628+00:00
-- url     : https://prove2.me/theorems/fb856897-2451-4f07-8219-b356b40c6553
-- title:
--   Mem Unif OIff
-- statement:
--   Definitions and structural lemmas for Mem Unif OIff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/MemUnifOIff.lean

import Mathlib
import Definitions.hex_c7.hex_c1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_CountUOfBas
import Definitions.hex_07.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensCntRes
import Theorems.hex_22.hex_36.Thm_PI_VolStabSW_red_add
import Theorems.hex_b4.hex_21.Thm_PI_VolStabSW_red_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.OmLocU
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.LocVol NumberField IsDedekindDomain PI.VolStabSW
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
def redO : v.adicCompletionIntegers F →+ 𝓞 F ⧸ v.asIdeal where
  toFun x := red v (x : Fv F v)
  map_zero' := red_zero v
  map_add' x y := red_add v x.2 y.2
end PI.OmLocU


